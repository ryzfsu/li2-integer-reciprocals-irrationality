/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G014.Coordinates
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
def q11EdgeS001G014082P05U : Rat := ((9560040981783864293 : Rat) / 6260933494163222500)
def q11EdgeS001G014082P05LogArgument : Rat := ((91752735678020461342422126095840389849 : Rat) / 39199288218334898470475471584506250000)
def q11EdgeS001G014082P05AtanArgument : Rat := ((9560040981783864293 : Rat) / 598625178750000000)
theorem q11EdgeS001G014082P05U_exact : q11EdgeS001G014082X - pinnedEdge 5 = q11EdgeS001G014082P05U := by
  have hBridge1 : q11EdgeS001G014082X = N3.frac (30076715578353367961) (12521866988326445000) := rfl
  have hBridge2 : pinnedEdge 5 = N3.frac (28) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (12521866988326445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((30076715578353367961 : Int) * 32 - (28 : Int) * 12521866988326445000) * (6260933494163222500 : Int) = (9560040981783864293 : Int) * 12521866988326445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G014082X - pinnedEdge 5) = N3.frac (9560040981783864293) (6260933494163222500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G014082P05U = N3.frac (9560040981783864293) (6260933494163222500) := rfl
  have hInt9 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (9560040981783864293 : Int) * 6260933494163222500 = (9560040981783864293 : Int) * 6260933494163222500 := rfl
  have hBridge12 : (q11EdgeS001G014082X - pinnedEdge 5) = q11EdgeS001G014082P05U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G014082P05LogArgument_exact : q11EdgeS001G014082P05U ^ 2 + q11EdgeS001G014082Y ^ 2 = q11EdgeS001G014082P05LogArgument := by
  have hBridge1 : q11EdgeS001G014082P05U = N3.frac (9560040981783864293) (6260933494163222500) := rfl
  have hInt2 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (9560040981783864293 : Int) * (9560040981783864293 : Int) * (39199288218334898470475471584506250000 : Int) = (91394383573386991890859626095840389849 : Int) * 6260933494163222500 * 6260933494163222500 := rfl
  have hBridge6 : (q11EdgeS001G014082P05U * q11EdgeS001G014082P05U) = N3.frac (91394383573386991890859626095840389849) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05U ^ 2) = (q11EdgeS001G014082P05U * q11EdgeS001G014082P05U) := pow_two q11EdgeS001G014082P05U
  have hBridge8 : (q11EdgeS001G014082P05U ^ 2) = N3.frac (91394383573386991890859626095840389849) (39199288218334898470475471584506250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt10 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (239450071500000 : Int) * (239450071500000 : Int) * (6271886114933583755276075453521 : Int) = (57336336741355112250000000000 : Int) * 2504373397665289 * 2504373397665289 := rfl
  have hBridge14 : (q11EdgeS001G014082Y * q11EdgeS001G014082Y) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G014082Y ^ 2) = (q11EdgeS001G014082Y * q11EdgeS001G014082Y) := pow_two q11EdgeS001G014082Y
  have hBridge16 : (q11EdgeS001G014082Y ^ 2) = N3.frac (57336336741355112250000000000) (6271886114933583755276075453521) := hBridge15.trans hBridge14
  have hInt17 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6271886114933583755276075453521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((91394383573386991890859626095840389849 : Int) * 6271886114933583755276075453521 + (57336336741355112250000000000 : Int) * 39199288218334898470475471584506250000) * (39199288218334898470475471584506250000 : Int) = (91752735678020461342422126095840389849 : Int) * 39199288218334898470475471584506250000 * 6271886114933583755276075453521 := rfl
  have hBridge21 : ((q11EdgeS001G014082P05U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = N3.frac (91752735678020461342422126095840389849) (39199288218334898470475471584506250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G014082P05LogArgument = N3.frac (91752735678020461342422126095840389849) (39199288218334898470475471584506250000) := rfl
  have hInt23 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (91752735678020461342422126095840389849 : Int) * 39199288218334898470475471584506250000 = (91752735678020461342422126095840389849 : Int) * 39199288218334898470475471584506250000 := rfl
  have hBridge26 : ((q11EdgeS001G014082P05U ^ 2) + (q11EdgeS001G014082Y ^ 2)) = q11EdgeS001G014082P05LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G014082P05AtanArgument_exact : q11EdgeS001G014082P05U / q11EdgeS001G014082Y = q11EdgeS001G014082P05AtanArgument := by
  have hBridge1 : q11EdgeS001G014082P05U = N3.frac (9560040981783864293) (6260933494163222500) := rfl
  have hBridge2 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
  have hInt3 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (239450071500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (9560040981783864293 : Int) * 2504373397665289 * (598625178750000000 : Int) = (9560040981783864293 : Int) * 6260933494163222500 * (239450071500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G014082P05U / q11EdgeS001G014082Y) = N3.frac (9560040981783864293) (598625178750000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G014082P05AtanArgument = N3.frac (9560040981783864293) (598625178750000000) := rfl
  have hInt10 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (9560040981783864293 : Int) * 598625178750000000 = (9560040981783864293 : Int) * 598625178750000000 := rfl
  have hBridge13 : (q11EdgeS001G014082P05U / q11EdgeS001G014082Y) = q11EdgeS001G014082P05AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G014082P05LogK : Int := 1
def q11EdgeS001G014082P05LogDown : Rat := ((643399436211 : Rat) / 549755813888)
def q11EdgeS001G014082P05LogUp : Rat := ((1286798872423 : Rat) / 1099511627776)
def q11EdgeS001G014082P05LogY : Rat := ((93643622323 : Rat) / 1193155250099)
theorem q11EdgeS001G014082P05LogK_exact : logRed q11EdgeS001G014082P05LogArgument = q11EdgeS001G014082P05LogK := by
  have hBridge1 : q11EdgeS001G014082P05LogArgument = N3.frac (91752735678020461342422126095840389849) (39199288218334898470475471584506250000) := rfl
  have hInt2 : (39199288218334898470475471584506250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (9570341654325262724784951893042462649 : Int) * 91752735678020461342422126095840389849 + (-22401045224768494863489023592222188909 : Int) * 39199288218334898470475471584506250000 = 1 := rfl
  have hBridge4 : q11EdgeS001G014082P05LogArgument.num = (91752735678020461342422126095840389849 : Int) ∧ q11EdgeS001G014082P05LogArgument.den = (39199288218334898470475471584506250000 : Nat) := N3.canonical hInt2 (9570341654325262724784951893042462649) (-22401045224768494863489023592222188909) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 126 ≤ 91752735678020461342422126095840389849 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (91752735678020461342422126095840389849 : Nat) < 2 ^ (126 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 91752735678020461342422126095840389849 = 126 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 124 ≤ 39199288218334898470475471584506250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (39199288218334898470475471584506250000 : Nat) < 2 ^ (124 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 39199288218334898470475471584506250000 = 124 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (156797152873339593881901886338025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (91752735678020461342422126095840389849 : Int) * 1 * (156797152873339593881901886338025000000 : Int) = (91752735678020461342422126095840389849 : Int) * 39199288218334898470475471584506250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G014082P05LogArgument / pow2z (2 : Int)) = N3.frac (91752735678020461342422126095840389849) (156797152873339593881901886338025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (91752735678020461342422126095840389849 : Int) * 3 ≤ (4 : Int) * 156797152873339593881901886338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 351930404459296991500341167064578830453 rfl
  have hBridge42 : (q11EdgeS001G014082P05LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (156797152873339593881901886338025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156797152873339593881901886338024999999 rfl
  have hInt44 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt45 : (91752735678020461342422126095840389849 : Int) * 3 < (2 : Int) * 156797152873339593881901886338025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38336098712617803736537394388528830452 rfl
  have hBridge46 : (q11EdgeS001G014082P05LogArgument / pow2z (2 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (126 : Int) - 124 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G014082P05LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G014082P05LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 91752735678020461342422126095840389849 : Int) - (Nat.log2 39199288218334898470475471584506250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS001G014082P05LogArgument 2 he hBridge42 hBridge46
theorem q11EdgeS001G014082P05LogDown_exact : rdn (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK) = q11EdgeS001G014082P05LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogArgument = N3.frac (91752735678020461342422126095840389849) (39199288218334898470475471584506250000) := rfl
  have hInt10 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78398576436669796940950943169012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91752735678020461342422126095840389849 : Int) * 1 * (78398576436669796940950943169012500000 : Int) = (91752735678020461342422126095840389849 : Int) * 39199288218334898470475471584506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK) = N3.frac (91752735678020461342422126095840389849) (78398576436669796940950943169012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78398576436669796940950943169012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1286798872422 : Int) * 78398576436669796940950943169012500000 ≤ (91752735678020461342422126095840389849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44675079681655399853506454337141845824 rfl
  have hInt18 : (91752735678020461342422126095840389849 : Int) * 1099511627776 < ((1286798872422 : Int)+1) * 78398576436669796940950943169012500000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33723496755014397087444488831870654175 rfl
  have hBridge19 : (rdn (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK)) = N3.frac (1286798872422) 1099511627776 := root129_rdn_cert (1286798872422 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P05LogDown = N3.frac (643399436211) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286798872422 : Int) * 549755813888 = (643399436211 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK)) = q11EdgeS001G014082P05LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P05LogUp_exact : rup (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK) = q11EdgeS001G014082P05LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G014082P05LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G014082P05LogK]
  have hBridge8 : pow2z q11EdgeS001G014082P05LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogArgument = N3.frac (91752735678020461342422126095840389849) (39199288218334898470475471584506250000) := rfl
  have hInt10 : (39199288218334898470475471584506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (78398576436669796940950943169012500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (91752735678020461342422126095840389849 : Int) * 1 * (78398576436669796940950943169012500000 : Int) = (91752735678020461342422126095840389849 : Int) * 39199288218334898470475471584506250000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK) = N3.frac (91752735678020461342422126095840389849) (78398576436669796940950943169012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (78398576436669796940950943169012500000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1286798872423 : Int)-1) * 78398576436669796940950943169012500000 < (91752735678020461342422126095840389849 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44675079681655399853506454337141845823 rfl
  have hInt18 : (91752735678020461342422126095840389849 : Int) * 1099511627776 ≤ (1286798872423 : Int) * 78398576436669796940950943169012500000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33723496755014397087444488831870654176 rfl
  have hBridge19 : (rup (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK)) = N3.frac (1286798872423) 1099511627776 := root129_rup_cert (1286798872423 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G014082P05LogUp = N3.frac (1286798872423) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1286798872423 : Int) * 1099511627776 = (1286798872423 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G014082P05LogArgument / pow2z q11EdgeS001G014082P05LogK)) = q11EdgeS001G014082P05LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G014082P05LogY_exact : logCoordinate q11EdgeS001G014082P05LogDown = q11EdgeS001G014082P05LogY := by
  have hBridge1 : q11EdgeS001G014082P05LogDown = N3.frac (643399436211) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((643399436211 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (93643622323 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G014082P05LogDown - (1 : Rat)) = N3.frac (93643622323) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((643399436211 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1193155250099 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G014082P05LogDown + (1 : Rat)) = N3.frac (1193155250099) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (93643622323 : Int) * 549755813888 * (1193155250099 : Int) = (93643622323 : Int) * 549755813888 * (1193155250099 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G014082P05LogDown - (1 : Rat)) / (q11EdgeS001G014082P05LogDown + (1 : Rat))) = N3.frac (93643622323) (1193155250099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G014082P05LogDown = ((q11EdgeS001G014082P05LogDown - (1 : Rat)) / (q11EdgeS001G014082P05LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G014082P05LogDown = N3.frac (93643622323) (1193155250099) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt23 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (93643622323 : Int) * 1193155250099 = (93643622323 : Int) * 1193155250099 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G014082P05LogDown = q11EdgeS001G014082P05LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G014082P05LogH0 : Rat := ((20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348 : Rat) / 20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465)
def q11EdgeS001G014082P05LogH1 : Rat := ((4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027 : Rat) / 14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465)
def q11EdgeS001G014082P05LogH2 : Rat := ((2008310035751170009317673812963613674392500297822149526043842950951259497568 : Rat) / 9997351878030675872734770076014112481789937823610205517773826826542320174465)
def q11EdgeS001G014082P05LogH3 : Rat := ((201608646680671394117318272967974688596195876504415 : Rat) / 1404497792178964862127801306994476193212831116303493)
def q11EdgeS001G014082P05LogH4 : Rat := ((15738736111242833609854772 : Rat) / 140938325633041916711470299)
def q11EdgeS001G014082P05LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P05LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P05LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P05LogP1 : Rat := ((8769128001772663916329 : Rat) / 1423619450838807239509801)
def q11EdgeS001G014082P05LogP2 : Rat := ((76897605911473433569682919584254867912836241 : Rat) / 2026692340806587102637519923512952659758775059601)
def q11EdgeS001G014082P05LogP3 : Rat := ((674324949267580818823402999674512464103717847007498889181102879289 : Rat) / 2885238637238290295161549805487478349722925778819684132113658535798649401)
def q11EdgeS001G014082P05LogP4 : Rat := ((5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081 : Rat) / 4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201)
def q11EdgeS001G014082P05LogP5 : Rat := ((51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649 : Rat) / 5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001)
def q11EdgeS001G014082P05LogP6 : Rat := ((454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521 : Rat) / 8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801)
theorem q11EdgeS001G014082P05LogH6_exact : hsum (q11EdgeS001G014082P05LogY ^ 2) 6 0 = q11EdgeS001G014082P05LogH6 := by
  have hBridge1 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt2 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge6 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge8 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G014082P05LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G014082P05LogH5_exact : hsum (q11EdgeS001G014082P05LogY ^ 2) 5 1 = q11EdgeS001G014082P05LogH5 := by
  have hBridge1 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt2 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge6 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge8 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P05LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8769128001772663916329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1423619450838807239509801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH6)) = q11EdgeS001G014082P05LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 5 0 q11EdgeS001G014082P05LogH6 q11EdgeS001G014082P05LogH5 q11EdgeS001G014082P05LogH6_exact hBridge32
theorem q11EdgeS001G014082P05LogH4_exact : hsum (q11EdgeS001G014082P05LogY ^ 2) 4 2 = q11EdgeS001G014082P05LogH4 := by
  have hBridge1 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt2 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge6 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge8 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogH4 = N3.frac (15738736111242833609854772) (140938325633041916711470299) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P05LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (15659813959226879634607811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8769128001772663916329 : Int) * (1 : Int) * (15659813959226879634607811 : Int) = (8769128001772663916329 : Int) * 1423619450838807239509801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH5) = N3.frac (8769128001772663916329) (15659813959226879634607811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (15659813959226879634607811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (140938325633041916711470299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 15659813959226879634607811 + (8769128001772663916329 : Int) * 9) * (140938325633041916711470299 : Int) = (15738736111242833609854772 : Int) * 9 * 15659813959226879634607811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH5)) = N3.frac (15738736111242833609854772) (140938325633041916711470299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (140938325633041916711470299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (140938325633041916711470299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15738736111242833609854772 : Int) * 140938325633041916711470299 = (15738736111242833609854772 : Int) * 140938325633041916711470299 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH5)) = q11EdgeS001G014082P05LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 4 1 q11EdgeS001G014082P05LogH5 q11EdgeS001G014082P05LogH4 q11EdgeS001G014082P05LogH5_exact hBridge32
theorem q11EdgeS001G014082P05LogH3_exact : hsum (q11EdgeS001G014082P05LogY ^ 2) 3 3 = q11EdgeS001G014082P05LogH3 := by
  have hBridge1 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt2 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge6 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge8 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogH3 = N3.frac (201608646680671394117318272967974688596195876504415) (1404497792178964862127801306994476193212831116303493) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P05LogH4 = N3.frac (15738736111242833609854772) (140938325633041916711470299) := rfl
  have hInt19 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (140938325633041916711470299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200642541739852123161114472427782313316118730900499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8769128001772663916329 : Int) * (15738736111242833609854772 : Int) * (200642541739852123161114472427782313316118730900499 : Int) = (138014991545610136600542934313196468582449371988 : Int) * 1423619450838807239509801 * 140938325633041916711470299 := rfl
  have hBridge23 : ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH4) = N3.frac (138014991545610136600542934313196468582449371988) (200642541739852123161114472427782313316118730900499) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200642541739852123161114472427782313316118730900499 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1404497792178964862127801306994476193212831116303493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200642541739852123161114472427782313316118730900499 + (138014991545610136600542934313196468582449371988 : Int) * 7) * (1404497792178964862127801306994476193212831116303493 : Int) = (201608646680671394117318272967974688596195876504415 : Int) * 7 * 200642541739852123161114472427782313316118730900499 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH4)) = N3.frac (201608646680671394117318272967974688596195876504415) (1404497792178964862127801306994476193212831116303493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1404497792178964862127801306994476193212831116303493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1404497792178964862127801306994476193212831116303493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (201608646680671394117318272967974688596195876504415 : Int) * 1404497792178964862127801306994476193212831116303493 = (201608646680671394117318272967974688596195876504415 : Int) * 1404497792178964862127801306994476193212831116303493 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH4)) = q11EdgeS001G014082P05LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 3 2 q11EdgeS001G014082P05LogH4 q11EdgeS001G014082P05LogH3 q11EdgeS001G014082P05LogH4_exact hBridge32
theorem q11EdgeS001G014082P05LogH2_exact : hsum (q11EdgeS001G014082P05LogY ^ 2) 2 4 = q11EdgeS001G014082P05LogH2 := by
  have hBridge1 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt2 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge6 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge8 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogH2 = N3.frac (2008310035751170009317673812963613674392500297822149526043842950951259497568) (9997351878030675872734770076014112481789937823610205517773826826542320174465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P05LogH3 = N3.frac (201608646680671394117318272967974688596195876504415) (1404497792178964862127801306994476193212831116303493) := rfl
  have hInt19 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1404497792178964862127801306994476193212831116303493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1999470375606135174546954015202822496357987564722041103554765365308464034893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8769128001772663916329 : Int) * (201608646680671394117318272967974688596195876504415 : Int) * (1999470375606135174546954015202822496357987564722041103554765365308464034893 : Int) = (1767932029006966954143959552158235606902546620021684497815517128559092535 : Int) * 1423619450838807239509801 * 1404497792178964862127801306994476193212831116303493 := rfl
  have hBridge23 : ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH3) = N3.frac (1767932029006966954143959552158235606902546620021684497815517128559092535) (1999470375606135174546954015202822496357987564722041103554765365308464034893) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1999470375606135174546954015202822496357987564722041103554765365308464034893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9997351878030675872734770076014112481789937823610205517773826826542320174465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1999470375606135174546954015202822496357987564722041103554765365308464034893 + (1767932029006966954143959552158235606902546620021684497815517128559092535 : Int) * 5) * (9997351878030675872734770076014112481789937823610205517773826826542320174465 : Int) = (2008310035751170009317673812963613674392500297822149526043842950951259497568 : Int) * 5 * 1999470375606135174546954015202822496357987564722041103554765365308464034893 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH3)) = N3.frac (2008310035751170009317673812963613674392500297822149526043842950951259497568) (9997351878030675872734770076014112481789937823610205517773826826542320174465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9997351878030675872734770076014112481789937823610205517773826826542320174465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9997351878030675872734770076014112481789937823610205517773826826542320174465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2008310035751170009317673812963613674392500297822149526043842950951259497568 : Int) * 9997351878030675872734770076014112481789937823610205517773826826542320174465 = (2008310035751170009317673812963613674392500297822149526043842950951259497568 : Int) * 9997351878030675872734770076014112481789937823610205517773826826542320174465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH3)) = q11EdgeS001G014082P05LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 2 3 q11EdgeS001G014082P05LogH3 q11EdgeS001G014082P05LogH2 q11EdgeS001G014082P05LogH3_exact hBridge32
theorem q11EdgeS001G014082P05LogH1_exact : hsum (q11EdgeS001G014082P05LogY ^ 2) 1 5 = q11EdgeS001G014082P05LogH1 := by
  have hBridge1 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt2 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge6 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge8 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogH1 = N3.frac (4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027) (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P05LogH2 = N3.frac (2008310035751170009317673812963613674392500297822149526043842950951259497568) (9997351878030675872734770076014112481789937823610205517773826826542320174465) := rfl
  have hInt19 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9997351878030675872734770076014112481789937823610205517773826826542320174465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8769128001772663916329 : Int) * (2008310035751170009317673812963613674392500297822149526043842950951259497568 : Int) * (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) = (17611127770746644694645377360186946735662403017665337826861502897147226122580160620954047730987872 : Int) * 1423619450838807239509801 * 9997351878030675872734770076014112481789937823610205517773826826542320174465 := rfl
  have hBridge23 : ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH2) = N3.frac (17611127770746644694645377360186946735662403017665337826861502897147226122580160620954047730987872) (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 + (17611127770746644694645377360186946735662403017665337826861502897147226122580160620954047730987872 : Int) * 3) * (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) = (4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027 : Int) * 3 * 14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH2)) = N3.frac (4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027) (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027 : Int) * 14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 = (4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027 : Int) * 14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH2)) = q11EdgeS001G014082P05LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 1 4 q11EdgeS001G014082P05LogH2 q11EdgeS001G014082P05LogH1 q11EdgeS001G014082P05LogH2_exact hBridge32
theorem q11EdgeS001G014082P05LogH0_exact : hsum (q11EdgeS001G014082P05LogY ^ 2) 0 6 = q11EdgeS001G014082P05LogH0 := by
  have hBridge1 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt2 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge6 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge8 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G014082P05LogH0 = N3.frac (20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348) (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G014082P05LogH1 = N3.frac (4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027) (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465) := rfl
  have hInt19 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8769128001772663916329 : Int) * (4761752657918862978124638491485571433709396614814293296071287558296533472288739339435982820863465027 : Int) * (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) = (41756418570071710184812631567089035979545365496949020553695257976769942487443873147041574834483633126501450764154945725883 : Int) * 1423619450838807239509801 * 14232424590444349000289979342376153460921202635389883874733278166198158738498477536445086319397431465 := rfl
  have hBridge23 : ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH1) = N3.frac (41756418570071710184812631567089035979545365496949020553695257976769942487443873147041574834483633126501450764154945725883) (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 + (41756418570071710184812631567089035979545365496949020553695257976769942487443873147041574834483633126501450764154945725883 : Int) * 1) * (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) = (20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348 : Int) * 1 * 20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH1)) = N3.frac (20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348) (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348 : Int) * 20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 = (20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348 : Int) * 20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G014082P05LogY ^ 2) * q11EdgeS001G014082P05LogH1)) = q11EdgeS001G014082P05LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 0 5 q11EdgeS001G014082P05LogH1 q11EdgeS001G014082P05LogH0 q11EdgeS001G014082P05LogH1_exact hBridge32
theorem q11EdgeS001G014082P05LogP0_exact : (q11EdgeS001G014082P05LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P05LogP0 := by
  have hBridge1 : q11EdgeS001G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P05LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G014082P05LogP1_exact : (q11EdgeS001G014082P05LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P05LogP1 := by
  have hBridge1 : q11EdgeS001G014082P05LogP1 = N3.frac (8769128001772663916329) (1423619450838807239509801) := rfl
  have hBridge2 : q11EdgeS001G014082P05LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt4 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge8 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge10 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8769128001772663916329 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1 * 1423619450838807239509801 := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogP0 * (q11EdgeS001G014082P05LogY ^ 2)) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8769128001772663916329 : Int) * 1423619450838807239509801 = (8769128001772663916329 : Int) * 1423619450838807239509801 := rfl
  have hBridge19 : (q11EdgeS001G014082P05LogP0 * (q11EdgeS001G014082P05LogY ^ 2)) = q11EdgeS001G014082P05LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 0 q11EdgeS001G014082P05LogP0 q11EdgeS001G014082P05LogP1 q11EdgeS001G014082P05LogP0_exact hBridge19
theorem q11EdgeS001G014082P05LogP2_exact : (q11EdgeS001G014082P05LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P05LogP2 := by
  have hBridge1 : q11EdgeS001G014082P05LogP2 = N3.frac (76897605911473433569682919584254867912836241) (2026692340806587102637519923512952659758775059601) := rfl
  have hBridge2 : q11EdgeS001G014082P05LogP1 = N3.frac (8769128001772663916329) (1423619450838807239509801) := rfl
  have hBridge3 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt4 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge8 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge10 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge9.trans hBridge8
  have hInt11 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2026692340806587102637519923512952659758775059601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8769128001772663916329 : Int) * (8769128001772663916329 : Int) * (2026692340806587102637519923512952659758775059601 : Int) = (76897605911473433569682919584254867912836241 : Int) * 1423619450838807239509801 * 1423619450838807239509801 := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogP1 * (q11EdgeS001G014082P05LogY ^ 2)) = N3.frac (76897605911473433569682919584254867912836241) (2026692340806587102637519923512952659758775059601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2026692340806587102637519923512952659758775059601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2026692340806587102637519923512952659758775059601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (76897605911473433569682919584254867912836241 : Int) * 2026692340806587102637519923512952659758775059601 = (76897605911473433569682919584254867912836241 : Int) * 2026692340806587102637519923512952659758775059601 := rfl
  have hBridge19 : (q11EdgeS001G014082P05LogP1 * (q11EdgeS001G014082P05LogY ^ 2)) = q11EdgeS001G014082P05LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 1 q11EdgeS001G014082P05LogP1 q11EdgeS001G014082P05LogP2 q11EdgeS001G014082P05LogP1_exact hBridge19
theorem q11EdgeS001G014082P05LogP3_exact : (q11EdgeS001G014082P05LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P05LogP3 := by
  have hBridge1 : q11EdgeS001G014082P05LogP3 = N3.frac (674324949267580818823402999674512464103717847007498889181102879289) (2885238637238290295161549805487478349722925778819684132113658535798649401) := rfl
  have hBridge2 : q11EdgeS001G014082P05LogP2 = N3.frac (76897605911473433569682919584254867912836241) (2026692340806587102637519923512952659758775059601) := rfl
  have hBridge3 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt4 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge8 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge10 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge9.trans hBridge8
  have hInt11 : (2026692340806587102637519923512952659758775059601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2885238637238290295161549805487478349722925778819684132113658535798649401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (76897605911473433569682919584254867912836241 : Int) * (8769128001772663916329 : Int) * (2885238637238290295161549805487478349722925778819684132113658535798649401 : Int) = (674324949267580818823402999674512464103717847007498889181102879289 : Int) * 2026692340806587102637519923512952659758775059601 * 1423619450838807239509801 := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogP2 * (q11EdgeS001G014082P05LogY ^ 2)) = N3.frac (674324949267580818823402999674512464103717847007498889181102879289) (2885238637238290295161549805487478349722925778819684132113658535798649401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2885238637238290295161549805487478349722925778819684132113658535798649401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2885238637238290295161549805487478349722925778819684132113658535798649401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (674324949267580818823402999674512464103717847007498889181102879289 : Int) * 2885238637238290295161549805487478349722925778819684132113658535798649401 = (674324949267580818823402999674512464103717847007498889181102879289 : Int) * 2885238637238290295161549805487478349722925778819684132113658535798649401 := rfl
  have hBridge19 : (q11EdgeS001G014082P05LogP2 * (q11EdgeS001G014082P05LogY ^ 2)) = q11EdgeS001G014082P05LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 2 q11EdgeS001G014082P05LogP2 q11EdgeS001G014082P05LogP3 q11EdgeS001G014082P05LogP2_exact hBridge19
theorem q11EdgeS001G014082P05LogP4_exact : (q11EdgeS001G014082P05LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P05LogP4 := by
  have hBridge1 : q11EdgeS001G014082P05LogP4 = N3.frac (5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081) (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201) := rfl
  have hBridge2 : q11EdgeS001G014082P05LogP3 = N3.frac (674324949267580818823402999674512464103717847007498889181102879289) (2885238637238290295161549805487478349722925778819684132113658535798649401) := rfl
  have hBridge3 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt4 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge8 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge10 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge9.trans hBridge8
  have hInt11 : (2885238637238290295161549805487478349722925778819684132113658535798649401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (674324949267580818823402999674512464103717847007498889181102879289 : Int) * (8769128001772663916329 : Int) * (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 : Int) = (5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081 : Int) * 2885238637238290295161549805487478349722925778819684132113658535798649401 * 1423619450838807239509801 := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogP3 * (q11EdgeS001G014082P05LogY ^ 2)) = N3.frac (5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081) (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081 : Int) * 4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 = (5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081 : Int) * 4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 := rfl
  have hBridge19 : (q11EdgeS001G014082P05LogP3 * (q11EdgeS001G014082P05LogY ^ 2)) = q11EdgeS001G014082P05LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 3 q11EdgeS001G014082P05LogP3 q11EdgeS001G014082P05LogP4 q11EdgeS001G014082P05LogP3_exact hBridge19
theorem q11EdgeS001G014082P05LogP5_exact : (q11EdgeS001G014082P05LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P05LogP5 := by
  have hBridge1 : q11EdgeS001G014082P05LogP5 = N3.frac (51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649) (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001) := rfl
  have hBridge2 : q11EdgeS001G014082P05LogP4 = N3.frac (5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081) (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201) := rfl
  have hBridge3 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt4 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge8 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge10 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge9.trans hBridge8
  have hInt11 : (4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5913241794916273956054254354180772298562974653194995228612431363580680989739896883010081 : Int) * (8769128001772663916329 : Int) * (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 : Int) = (51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649 : Int) * 4107481844284083405567093605303363192185051265624786111034135112899901511832172449190501102279201 * 1423619450838807239509801 := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogP4 * (q11EdgeS001G014082P05LogY ^ 2)) = N3.frac (51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649) (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649 : Int) * 5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 = (51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649 : Int) * 5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 := rfl
  have hBridge19 : (q11EdgeS001G014082P05LogP4 * (q11EdgeS001G014082P05LogY ^ 2)) = q11EdgeS001G014082P05LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 4 q11EdgeS001G014082P05LogP4 q11EdgeS001G014082P05LogP5 q11EdgeS001G014082P05LogP4_exact hBridge19
theorem q11EdgeS001G014082P05LogP6_exact : (q11EdgeS001G014082P05LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P05LogP6 := by
  have hBridge1 : q11EdgeS001G014082P05LogP6 = N3.frac (454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521) (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801) := rfl
  have hBridge2 : q11EdgeS001G014082P05LogP5 = N3.frac (51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649) (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001) := rfl
  have hBridge3 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hInt4 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge8 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge10 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge9.trans hBridge8
  have hInt11 : (5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (51853974205052745962082739009963927988436929271822960026660273832908111183655482137753551055065270127447512649 : Int) * (8769128001772663916329 : Int) * (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 : Int) = (454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521 : Int) * 5847491047490077968728111021247812011369306704718790997689368128681117588324518619625087218562015235458489850379077949001 * 1423619450838807239509801 := rfl
  have hBridge15 : (q11EdgeS001G014082P05LogP5 * (q11EdgeS001G014082P05LogY ^ 2)) = N3.frac (454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521) (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521 : Int) * 8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 = (454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521 : Int) * 8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 := rfl
  have hBridge19 : (q11EdgeS001G014082P05LogP5 * (q11EdgeS001G014082P05LogY ^ 2)) = q11EdgeS001G014082P05LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05LogY ^ 2) 5 q11EdgeS001G014082P05LogP5 q11EdgeS001G014082P05LogP6 q11EdgeS001G014082P05LogP5_exact hBridge19
def q11EdgeS001G014082P05LogPositive : QI := ⟨((467533627491 : Rat) / 549755813888), ((116883406873 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082P05LogPositive_exact : logPos q11EdgeS001G014082P05LogArgument q11EdgeS001G014082P05LogK = q11EdgeS001G014082P05LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G014082P05LogArgument q11EdgeS001G014082P05LogK q11EdgeS001G014082P05LogDown q11EdgeS001G014082P05LogUp q11EdgeS001G014082P05LogY q11EdgeS001G014082P05LogH0 q11EdgeS001G014082P05LogP6 q11EdgeS001G014082P05LogPositive
    q11EdgeS001G014082P05LogDown_exact q11EdgeS001G014082P05LogUp_exact q11EdgeS001G014082P05LogY_exact q11EdgeS001G014082P05LogH0_exact q11EdgeS001G014082P05LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P05LogDown = N3.frac (643399436211) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082P05LogUp = N3.frac (1286798872423) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P05LogY = N3.frac (93643622323) (1193155250099) := rfl
  have hBridge7 : q11EdgeS001G014082P05LogH0 = N3.frac (20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348) (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465) := rfl
  have hBridge8 : q11EdgeS001G014082P05LogP6 = N3.frac (454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521) (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (643399436211 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 643399436210 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G014082P05LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (1193155250099 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1193155250098 rfl
  have hInt15 : (0 : Int) * 1193155250099 ≤ (93643622323 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 93643622323 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G014082P05LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (93643622323 : Int) * (20303312898123191871827717320190757655374193097347559827547355823856842386031900890147968787151866423990168782327660039014348 : Int) * (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 : Int) = (1901275764937542755172698184455148972195081929648888465556491600166544661616909497586783900689641754252679952117316193529799049290090404 : Int) * 1193155250099 * 20261556479553120161642904688623668619394647731850610806993660565880072443544457017000927212317382790863667331563505093288465 := rfl
  have hBridge21 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0) = N3.frac (1901275764937542755172698184455148972195081929648888465556491600166544661616909497586783900689641754252679952117316193529799049290090404) (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (1901275764937542755172698184455148972195081929648888465556491600166544661616909497586783900689641754252679952117316193529799049290090404 : Int) * (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 : Int) = (3802551529875085510345396368910297944390163859297776931112983200333089323233818995173567801379283508505359904234632387059598098580180808 : Int) * 1 * 24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) = N3.frac (3802551529875085510345396368910297944390163859297776931112983200333089323233818995173567801379283508505359904234632387059598098580180808) (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (9932542573902186150630074442038573023599472138074559601608955498020907065284430890403236083322685745277049456790112302512999303136909153796798293757903471299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (93643622323 : Int) * (454714137204725445084538430126128088984319793452565071882867820265822658470752882897683412397003316981662403377535472728766105145521 : Int) * (9932542573902186150630074442038573023599472138074559601608955498020907065284430890403236083322685745277049456790112302512999303136909153796798293757903471299 : Int) = (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283 : Int) * 1193155250099 * 8324601993812666501901257575952792835282873412643958222332930801762760475562520135852016399268524462134718457668249940821902731430415935717658801 := rfl
  have hBridge31 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) = N3.frac (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283) (9932542573902186150630074442038573023599472138074559601608955498020907065284430890403236083322685745277049456790112302512999303136909153796798293757903471299) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1193155250099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (93643622323 : Int) * (93643622323 : Int) * (1423619450838807239509801 : Int) = (8769128001772663916329 : Int) * 1193155250099 * 1193155250099 := rfl
  have hBridge36 : (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) = N3.frac (8769128001772663916329) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G014082P05LogY ^ 2) = (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogY) := pow_two q11EdgeS001G014082P05LogY
  have hBridge38 : (q11EdgeS001G014082P05LogY ^ 2) = N3.frac (8769128001772663916329) (1423619450838807239509801) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 1423619450838807239509801 - (8769128001772663916329 : Int) * 1) * (1423619450838807239509801 : Int) = (1414850322837034575593472 : Int) * 1 * 1423619450838807239509801 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2)) = N3.frac (1414850322837034575593472) (1423619450838807239509801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (9932542573902186150630074442038573023599472138074559601608955498020907065284430890403236083322685745277049456790112302512999303136909153796798293757903471299 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1423619450838807239509801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9871360677881950565660965676552954394736178071500387191370099616985262714687995808475568015654413728544985087759569159848366245809959249881797438008855625728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (1414850322837034575593472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283 : Int) * 1423619450838807239509801 * (9871360677881950565660965676552954394736178071500387191370099616985262714687995808475568015654413728544985087759569159848366245809959249881797438008855625728 : Int) = (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283 : Int) * 9932542573902186150630074442038573023599472138074559601608955498020907065284430890403236083322685745277049456790112302512999303136909153796798293757903471299 * (1414850322837034575593472 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))) = N3.frac (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283) (9871360677881950565660965676552954394736178071500387191370099616985262714687995808475568015654413728544985087759569159848366245809959249881797438008855625728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (9871360677881950565660965676552954394736178071500387191370099616985262714687995808475568015654413728544985087759569159848366245809959249881797438008855625728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283 : Int) * (4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 : Int) = (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283 : Int) * 1 * 9871360677881950565660965676552954394736178071500387191370099616985262714687995808475568015654413728544985087759569159848366245809959249881797438008855625728 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2)))) = N3.frac (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283) (4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS001G014082P05LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G014082P05LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS001G014082P05LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G014082P05LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1286798872423 : Int) * 549755813888 - (643399436211 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge70 : (q11EdgeS001G014082P05LogUp - q11EdgeS001G014082P05LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1286798872422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (643399436211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 549755813888 * (1286798872422 : Int) = (1 : Int) * 1099511627776 * (643399436211 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G014082P05LogUp - q11EdgeS001G014082P05LogDown) / q11EdgeS001G014082P05LogDown) = N3.frac (1) (1286798872422) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((3802551529875085510345396368910297944390163859297776931112983200333089323233818995173567801379283508505359904234632387059598098580180808 : Int) * 4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 - (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283 : Int) * 24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035) * (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 : Int) = (128096220467807842218905666779269343637049652602392769592163775200699285749176730218992544260299845412178011329378179921761653708700491014740550767641517668433 : Int) * 24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 * 4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) = N3.frac (128096220467807842218905666779269343637049652602392769592163775200699285749176730218992544260299845412178011329378179921761653708700491014740550767641517668433) (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G014082P05LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (77666020958448497931197134810983537441800564851644701317599603500488679310012784404681621674679673443313719724670835083722135093624271213078335631917056000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((128096220467807842218905666779269343637049652602392769592163775200699285749176730218992544260299845412178011329378179921761653708700491014740550767641517668433 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560) * (77666020958448497931197134810983537441800564851644701317599603500488679310012784404681621674679673443313719724670835083722135093624271213078335631917056000000000000000000000 : Int) = (66050191001544291004270551086223540173359559387884461583083461508245833028839232180035568642136946055966779665391014722036175064044217189602385785258314747275164404762606977 : Int) * 814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 * 1000000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) + ((q11EdgeS001G014082P05LogK : Rat) * L2.lo)) = N3.frac (66050191001544291004270551086223540173359559387884461583083461508245833028839232180035568642136946055966779665391014722036175064044217189602385785258314747275164404762606977) (77666020958448497931197134810983537441800564851644701317599603500488679310012784404681621674679673443313719724670835083722135093624271213078335631917056000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((3802551529875085510345396368910297944390163859297776931112983200333089323233818995173567801379283508505359904234632387059598098580180808 : Int) * 4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 + (42581078929328112510404593557510464019169379407125371806980620655102942494730999707534111322126834752409046418574411390747839368050875479065283 : Int) * 24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035) * (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 : Int) = (128096220467821893974952345056397777152923631055519095487368126573395589353992914190015805490203331668914313184846474907079783264459437801732007556549609211823 : Int) * 24175182488756217066220839250483593051664718956478218625524433290790151702417524670144896802927441737198057607203989876283658783426808035 * 4935680338940975282830482838276477197368089035750193595685049808492631357343997904237784007827206864272492543879784579924183122904979624940898719004427812864 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) = N3.frac (128096220467821893974952345056397777152923631055519095487368126573395589353992914190015805490203331668914313184846474907079783264459437801732007556549609211823) (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1286798872422 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (116341036560751560238147095473659819652247812985540277612576174057326310565965664885604908755927018943565895677166350812498602182760234016464041233675798446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((128096220467821893974952345056397777152923631055519095487368126573395589353992914190015805490203331668914313184846474907079783264459437801732007556549609211823 : Int) * 1286798872422 + (1 : Int) * 814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560) * (116341036560751560238147095473659819652247812985540277612576174057326310565965664885604908755927018943565895677166350812498602182760234016464041233675798446080 : Int) = (18299460066922110344210859494601452743441444052800064792094857980761407904411289115742241158819726472952270216020537359273310121225343055099383969146266370329 : Int) * 814387255925260921667029668315618737565734690898781943288033218401284173961759654199234361291489132604961269740164455687490215279321638115248288635730589122560 * 1286798872422 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) + ((q11EdgeS001G014082P05LogUp - q11EdgeS001G014082P05LogDown) / q11EdgeS001G014082P05LogDown)) = N3.frac (18299460066922110344210859494601452743441444052800064792094857980761407904411289115742241158819726472952270216020537359273310121225343055099383969146266370329) (116341036560751560238147095473659819652247812985540277612576174057326310565965664885604908755927018943565895677166350812498602182760234016464041233675798446080) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G014082P05LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (116341036560751560238147095473659819652247812985540277612576174057326310565965664885604908755927018943565895677166350812498602182760234016464041233675798446080 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (11095145851206928275885304972997648205971509264520671616799943357212668472858969200668803096382810491901959960667262154817447870517753030439762233131008000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((18299460066922110344210859494601452743441444052800064792094857980761407904411289115742241158819726472952270216020537359273310121225343055099383969146266370329 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 116341036560751560238147095473659819652247812985540277612576174057326310565965664885604908755927018943565895677166350812498602182760234016464041233675798446080) * (11095145851206928275885304972997648205971509264520671616799943357212668472858969200668803096382810491901959960667262154817447870517753030439762233131008000000000000000000000 : Int) = (9435741571657998153581955919221407142324641348738352565486079661508739712108497538344985311649511923497081948528665232760490982180586755816428865750066144212631173781248969 : Int) * 116341036560751560238147095473659819652247812985540277612576174057326310565965664885604908755927018943565895677166350812498602182760234016464041233675798446080 * 500000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) + ((q11EdgeS001G014082P05LogUp - q11EdgeS001G014082P05LogDown) / q11EdgeS001G014082P05LogDown)) + ((q11EdgeS001G014082P05LogK : Rat) * L2.hi)) = N3.frac (9435741571657998153581955919221407142324641348738352565486079661508739712108497538344985311649511923497081948528665232760490982180586755816428865750066144212631173781248969) (11095145851206928275885304972997648205971509264520671616799943357212668472858969200668803096382810491901959960667262154817447870517753030439762233131008000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (77666020958448497931197134810983537441800564851644701317599603500488679310012784404681621674679673443313719724670835083722135093624271213078335631917056000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (935067254982 : Int) * 77666020958448497931197134810983537441800564851644701317599603500488679310012784404681621674679673443313719724670835083722135093624271213078335631917056000000000000000000000 ≤ (66050191001544291004270551086223540173359559387884461583083461508245833028839232180035568642136946055966779665391014722036175064044217189602385785258314747275164404762606977 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32753489719736643504437805323425613778503599220294817622468261927976425468686158286819520314013222467144623300698008596741438875956699492531732188289083258548124138604593152 rfl
  have hInt114 : (66050191001544291004270551086223540173359559387884461583083461508245833028839232180035568642136946055966779665391014722036175064044217189602385785258314747275164404762606977 : Int) * 1099511627776 < ((935067254982 : Int)+1) * 77666020958448497931197134810983537441800564851644701317599603500488679310012784404681621674679673443313719724670835083722135093624271213078335631917056000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 44912531238711854426759329487557923663296965631349883695131341572512253841326626117862101360666450976169096423972826486980696217667571720546603443627972741451875861395406847 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) + ((q11EdgeS001G014082P05LogK : Rat) * L2.lo))) = N3.frac (935067254982) 1099511627776 := root129_rdn_cert (935067254982 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (11095145851206928275885304972997648205971509264520671616799943357212668472858969200668803096382810491901959960667262154817447870517753030439762233131008000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((935067254984 : Int)-1) * 11095145851206928275885304972997648205971509264520671616799943357212668472858969200668803096382810491901959960667262154817447870517753030439762233131008000000000000000000000 < (9435741571657998153581955919221407142324641348738352565486079661508739712108497538344985311649511923497081948528665232760490982180586755816428865750066144212631173781248969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3274716571061762516297888730105157305804471217501583595546169842044776947064377999760127390739704434107086129872811999611812732070625355162853423085199744142586851511762943 rfl
  have hInt118 : (9435741571657998153581955919221407142324641348738352565486079661508739712108497538344985311649511923497081948528665232760490982180586755816428865750066144212631173781248969 : Int) * 1099511627776 ≤ (935067254984 : Int) * 11095145851206928275885304972997648205971509264520671616799943357212668472858969200668803096382810491901959960667262154817447870517753030439762233131008000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7820429280145165759587416242892490900167038047019088021253773515167891525794591200908675705643106057794873830794450155205635138447127675276908810045808255857413148488237056 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) + ((q11EdgeS001G014082P05LogUp - q11EdgeS001G014082P05LogDown) / q11EdgeS001G014082P05LogDown)) + ((q11EdgeS001G014082P05LogK : Rat) * L2.hi))) = N3.frac (935067254984) 1099511627776 := root129_rup_cert (935067254984 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G014082P05LogPositive.lo = N3.frac (467533627491) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G014082P05LogPositive.hi = N3.frac (116883406873) (137438953472) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (935067254982 : Int) * 549755813888 = (467533627491 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) - ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) + ((q11EdgeS001G014082P05LogK : Rat) * L2.lo))) = q11EdgeS001G014082P05LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (935067254984 : Int) * 137438953472 = (116883406873 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogH0)) + ((2 : Rat) * ((q11EdgeS001G014082P05LogY * q11EdgeS001G014082P05LogP6) / ((1 : Rat) - (q11EdgeS001G014082P05LogY ^ 2))))) + ((q11EdgeS001G014082P05LogUp - q11EdgeS001G014082P05LogDown) / q11EdgeS001G014082P05LogDown)) + ((q11EdgeS001G014082P05LogK : Rat) * L2.hi))) = q11EdgeS001G014082P05LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G014082P05LogValue : QI := ⟨((467533627491 : Rat) / 549755813888), ((116883406873 : Rat) / 137438953472)⟩
theorem q11EdgeS001G014082P05LogValue_exact : logI q11EdgeS001G014082P05LogArgument = q11EdgeS001G014082P05LogValue := by
  refine q11LogI082_exact q11EdgeS001G014082P05LogArgument q11EdgeS001G014082P05LogK q11EdgeS001G014082P05LogPositive q11EdgeS001G014082P05LogValue q11EdgeS001G014082P05LogK_exact q11EdgeS001G014082P05LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P05LogArgument = N3.frac (91752735678020461342422126095840389849) (39199288218334898470475471584506250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (39199288218334898470475471584506250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39199288218334898470475471584506249999 rfl
  have hInt7 : (0 : Int) * 39199288218334898470475471584506250000 < (91752735678020461342422126095840389849 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91752735678020461342422126095840389848 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G014082P05LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P05LogPositive.lo = N3.frac (467533627491) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G014082P05LogPositive.hi = N3.frac (116883406873) (137438953472) := rfl
  have hBridge11 : q11EdgeS001G014082P05LogValue.lo = N3.frac (467533627491) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G014082P05LogValue.hi = N3.frac (116883406873) (137438953472) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (467533627491 : Int) * 549755813888 = (467533627491 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G014082P05LogPositive.lo = q11EdgeS001G014082P05LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (116883406873 : Int) * 137438953472 = (116883406873 : Int) * 137438953472 := rfl
  have hBridge20 : q11EdgeS001G014082P05LogPositive.hi = q11EdgeS001G014082P05LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G014082P05AtanMagnitude : Rat := ((9560040981783864293 : Rat) / 598625178750000000)
def q11EdgeS001G014082P05AtanReduced : Rat := ((598625178750000000 : Rat) / 9560040981783864293)
def q11EdgeS001G014082P05AtanRatio : Rat := ((598625178750000000 : Rat) / 9560040981783864293)
def q11EdgeS001G014082P05AtanDown : Rat := ((34424295145 : Rat) / 549755813888)
def q11EdgeS001G014082P05AtanUp : Rat := ((68848590291 : Rat) / 1099511627776)
def q11EdgeS001G014082P05AtanIndex : Nat := 0
theorem q11EdgeS001G014082P05AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G014082P05AtanArgument = q11EdgeS001G014082P05AtanMagnitude := by
  have hBridge1 : q11EdgeS001G014082P05AtanArgument = N3.frac (9560040981783864293) (598625178750000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt5 : (0 : Int) * 598625178750000000 ≤ (9560040981783864293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9560040981783864293 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G014082P05AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G014082P05AtanMagnitude = N3.frac (9560040981783864293) (598625178750000000) := rfl
  have hInt8 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9560040981783864293 : Int) * 598625178750000000 = (9560040981783864293 : Int) * 598625178750000000 := rfl
  have hBridge11 : q11EdgeS001G014082P05AtanArgument = q11EdgeS001G014082P05AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G014082P05AtanReduced_exact : q11AtanPArg082 q11EdgeS001G014082P05AtanMagnitude = q11EdgeS001G014082P05AtanReduced := by
  have hBridge1 : q11EdgeS001G014082P05AtanMagnitude = N3.frac (9560040981783864293) (598625178750000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt5 : (1 : Int) * 598625178750000000 < (9560040981783864293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8961415803033864292 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (598625178750000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 598625178750000000 * (9560040981783864293 : Int) = (598625178750000000 : Int) * 1 * (9560040981783864293 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G014082P05AtanMagnitude) = N3.frac (598625178750000000) (9560040981783864293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G014082P05AtanReduced = N3.frac (598625178750000000) (9560040981783864293) := rfl
  have hInt14 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (598625178750000000 : Int) * 9560040981783864293 = (598625178750000000 : Int) * 9560040981783864293 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G014082P05AtanMagnitude) = q11EdgeS001G014082P05AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G014082P05AtanIndex_exact : atIdx q11EdgeS001G014082P05AtanReduced = q11EdgeS001G014082P05AtanIndex := by
  have hBridge1 : q11EdgeS001G014082P05AtanReduced = N3.frac (598625178750000000) (9560040981783864293) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (9560040981783864293 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9560040981783864292 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (598625178750000000 : Int) * 8 < (1 : Int) * 9560040981783864293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4771039551783864292 rfl
  have hBridge13 : q11EdgeS001G014082P05AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G014082P05AtanIndex]
theorem q11EdgeS001G014082P05AtanRatio_exact : (q11EdgeS001G014082P05AtanReduced - (q11EdgeS001G014082P05AtanIndex : Rat) / 4) / (1 + q11EdgeS001G014082P05AtanReduced * ((q11EdgeS001G014082P05AtanIndex : Rat) / 4)) = q11EdgeS001G014082P05AtanRatio := by
  have hBridge1 : q11EdgeS001G014082P05AtanReduced = N3.frac (598625178750000000) (9560040981783864293) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G014082P05AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G014082P05AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G014082P05AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((598625178750000000 : Int) * 1 - (0 : Int) * 9560040981783864293) * (9560040981783864293 : Int) = (598625178750000000 : Int) * 9560040981783864293 * 1 := rfl
  have hBridge16 : (q11EdgeS001G014082P05AtanReduced - ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (598625178750000000) (9560040981783864293) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (598625178750000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 9560040981783864293 * 1 := rfl
  have hBridge22 : (q11EdgeS001G014082P05AtanReduced * ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G014082P05AtanReduced * ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (598625178750000000 : Int) * 1 * (9560040981783864293 : Int) = (598625178750000000 : Int) * 9560040981783864293 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P05AtanReduced - ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P05AtanReduced * ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat))))) = N3.frac (598625178750000000) (9560040981783864293) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G014082P05AtanRatio = N3.frac (598625178750000000) (9560040981783864293) := rfl
  have hInt35 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (9560040981783864293 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (598625178750000000 : Int) * 9560040981783864293 = (598625178750000000 : Int) * 9560040981783864293 := rfl
  have hBridge38 : ((q11EdgeS001G014082P05AtanReduced - ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G014082P05AtanReduced * ((q11EdgeS001G014082P05AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G014082P05AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G014082P05AtanDown_exact : rdn q11EdgeS001G014082P05AtanRatio = q11EdgeS001G014082P05AtanDown := by
  have hBridge1 : q11EdgeS001G014082P05AtanRatio = N3.frac (598625178750000000) (9560040981783864293) := rfl
  have hInt2 : 0 < (9560040981783864293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (68848590290 : Int) * 9560040981783864293 ≤ (598625178750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4664838918282485030 rfl
  have hInt4 : (598625178750000000 : Int) * 1099511627776 < ((68848590290 : Int)+1) * 9560040981783864293 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4895202063501379262 rfl
  have hBridge5 : (rdn q11EdgeS001G014082P05AtanRatio) = N3.frac (68848590290) 1099511627776 := root129_rdn_cert (68848590290 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68848590290 : Int) * 549755813888 = (34424295145 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G014082P05AtanRatio) = q11EdgeS001G014082P05AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G014082P05AtanUp_exact : rup q11EdgeS001G014082P05AtanRatio = q11EdgeS001G014082P05AtanUp := by
  have hBridge1 : q11EdgeS001G014082P05AtanRatio = N3.frac (598625178750000000) (9560040981783864293) := rfl
  have hInt2 : 0 < (9560040981783864293 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((68848590291 : Int)-1) * 9560040981783864293 < (598625178750000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4664838918282485029 rfl
  have hInt4 : (598625178750000000 : Int) * 1099511627776 ≤ (68848590291 : Int) * 9560040981783864293 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4895202063501379263 rfl
  have hBridge5 : (rup q11EdgeS001G014082P05AtanRatio) = N3.frac (68848590291) 1099511627776 := root129_rup_cert (68848590291 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G014082P05AtanUp = N3.frac (68848590291) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (68848590291 : Int) * 1099511627776 = (68848590291 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G014082P05AtanRatio) = q11EdgeS001G014082P05AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G014082P05AtanH0 : Rat := ((1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457 : Rat) / (693 * 2 ^ 390))
def q11EdgeS001G014082P05AtanH1 : Rat := ((1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591 : Rat) / (693 * 2 ^ 312))
def q11EdgeS001G014082P05AtanH2 : Rat := ((19078222280901509579698523213543378334476298772426407620382542835898323637 : Rat) / (3465 * 2 ^ 234))
def q11EdgeS001G014082P05AtanH3 : Rat := ((9015551995911876650401697990102338115424866903839 : Rat) / (693 * 2 ^ 156))
def q11EdgeS001G014082P05AtanH4 : Rat := ((3313880715074159595302759 : Rat) / (99 * 2 ^ 78))
def q11EdgeS001G014082P05AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G014082P05AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G014082P05AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G014082P05AtanP1 : Rat := ((1185032096230070571025 : Rat) / (1 * 2 ^ 78))
def q11EdgeS001G014082P05AtanP2 : Rat := ((1404301069095435238072277704451769569550625 : Rat) / (1 * 2 ^ 156))
def q11EdgeS001G014082P05AtanP3 : Rat := ((1664141839648292793062855013044744775599189731298230746395640625 : Rat) / (1 * 2 ^ 234))
def q11EdgeS001G014082P05AtanP4 : Rat := ((1972061492662582374699446043918884454781345717579510250499970717501956999164437890625 : Rat) / (1 * 2 ^ 312))
def q11EdgeS001G014082P05AtanP5 : Rat := ((2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625 : Rat) / (1 * 2 ^ 390))
def q11EdgeS001G014082P05AtanP6 : Rat := ((2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS001G014082P05AtanH6_exact : hsum (-q11EdgeS001G014082P05AtanDown ^ 2) 6 0 = q11EdgeS001G014082P05AtanH6 := by
  have hBridge1 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge8 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (-1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G014082P05AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G014082P05AtanH5_exact : hsum (-q11EdgeS001G014082P05AtanDown ^ 2) 5 1 = q11EdgeS001G014082P05AtanH5 := by
  have hBridge1 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge8 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (-1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P05AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1185032096230070571025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH6)) = q11EdgeS001G014082P05AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P05AtanDown ^ 2) 5 0 q11EdgeS001G014082P05AtanH6 q11EdgeS001G014082P05AtanH5 q11EdgeS001G014082P05AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d4c0b75183f135b2 : q11EdgeS001G014082P05AtanH4 = N3.frac (3313880715074159595302759) (((99 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanH4_exact : hsum (-q11EdgeS001G014082P05AtanDown ^ 2) 4 2 = q11EdgeS001G014082P05AtanH4 := by
  have hBridge1 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge8 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (-1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P05AtanH4 = N3.frac (3313880715074159595302759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d4c0b75183f135b2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P05AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1185032096230070571025 : Int) * (1 : Int) * (((11 * 2 ^ 78 : Nat) : Int) : Int) = (-1185032096230070571025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH5) = N3.frac (-1185032096230070571025) (((11 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 78 : Nat) : Int) + (-1185032096230070571025 : Int) * 9) * (((99 * 2 ^ 78 : Nat) : Int) : Int) = (3313880715074159595302759 : Int) * 9 * ((11 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH5)) = N3.frac (3313880715074159595302759) (((99 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3313880715074159595302759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) = (3313880715074159595302759 : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH5)) = q11EdgeS001G014082P05AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P05AtanDown ^ 2) 4 1 q11EdgeS001G014082P05AtanH5 q11EdgeS001G014082P05AtanH4 q11EdgeS001G014082P05AtanH5_exact hBridge33
private theorem root158SharedFracBridge_bc0387fca6fb32af : q11EdgeS001G014082P05AtanH3 = N3.frac (9015551995911876650401697990102338115424866903839) (((693 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanH3_exact : hsum (-q11EdgeS001G014082P05AtanDown ^ 2) 3 3 = q11EdgeS001G014082P05AtanH3 := by
  have hBridge1 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge8 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (-1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P05AtanH3 = N3.frac (9015551995911876650401697990102338115424866903839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc0387fca6fb32af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P05AtanH4 = N3.frac (3313880715074159595302759) (((99 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_d4c0b75183f135b2
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1185032096230070571025 : Int) * (3313880715074159595302759 : Int) * (((99 * 2 ^ 156 : Nat) : Int) : Int) = (-3927055010440736569085987475666152670887957975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((99 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH4) = N3.frac (-3927055010440736569085987475666152670887957975) (((99 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 156 : Nat) : Int) + (-3927055010440736569085987475666152670887957975 : Int) * 7) * (((693 * 2 ^ 156 : Nat) : Int) : Int) = (9015551995911876650401697990102338115424866903839 : Int) * 7 * ((99 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH4)) = N3.frac (9015551995911876650401697990102338115424866903839) (((693 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (9015551995911876650401697990102338115424866903839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) = (9015551995911876650401697990102338115424866903839 : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH4)) = q11EdgeS001G014082P05AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P05AtanDown ^ 2) 3 2 q11EdgeS001G014082P05AtanH4 q11EdgeS001G014082P05AtanH3 q11EdgeS001G014082P05AtanH4_exact hBridge33
private theorem root158SharedFracBridge_c6a65fad6abea3bb : q11EdgeS001G014082P05AtanH2 = N3.frac (19078222280901509579698523213543378334476298772426407620382542835898323637) (((3465 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanH2_exact : hsum (-q11EdgeS001G014082P05AtanDown ^ 2) 2 4 = q11EdgeS001G014082P05AtanH2 := by
  have hBridge1 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge8 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (-1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P05AtanH2 = N3.frac (19078222280901509579698523213543378334476298772426407620382542835898323637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6a65fad6abea3bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P05AtanH3 = N3.frac (9015551995911876650401697990102338115424866903839) (((693 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_bc0387fca6fb32af
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1185032096230070571025 : Int) * (9015551995911876650401697990102338115424866903839 : Int) * (((693 * 2 ^ 234 : Nat) : Int) : Int) = (-10683718480386647814124007337707243943635059685980782105594862494664975 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH3) = N3.frac (-10683718480386647814124007337707243943635059685980782105594862494664975) (((693 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 234 : Nat) : Int) + (-10683718480386647814124007337707243943635059685980782105594862494664975 : Int) * 5) * (((3465 * 2 ^ 234 : Nat) : Int) : Int) = (19078222280901509579698523213543378334476298772426407620382542835898323637 : Int) * 5 * ((693 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH3)) = N3.frac (19078222280901509579698523213543378334476298772426407620382542835898323637) (((3465 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (19078222280901509579698523213543378334476298772426407620382542835898323637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) = (19078222280901509579698523213543378334476298772426407620382542835898323637 : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH3)) = q11EdgeS001G014082P05AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P05AtanDown ^ 2) 2 3 q11EdgeS001G014082P05AtanH3 q11EdgeS001G014082P05AtanH2 q11EdgeS001G014082P05AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d488339b28b4029 : q11EdgeS001G014082P05AtanH1 = N3.frac (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591) (((693 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanH1_exact : hsum (-q11EdgeS001G014082P05AtanDown ^ 2) 1 5 = q11EdgeS001G014082P05AtanH1 := by
  have hBridge1 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge8 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (-1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P05AtanH1 = N3.frac (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d488339b28b4029
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P05AtanH2 = N3.frac (19078222280901509579698523213543378334476298772426407620382542835898323637) (((3465 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_c6a65fad6abea3bb
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1185032096230070571025 : Int) * (19078222280901509579698523213543378334476298772426407620382542835898323637 : Int) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (-4521661148375990832220621654527142439542916092726253666206589436929039512327420668000968963585 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((3465 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH2) = N3.frac (-4521661148375990832220621654527142439542916092726253666206589436929039512327420668000968963585) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 312 : Nat) : Int) + (-4521661148375990832220621654527142439542916092726253666206589436929039512327420668000968963585 : Int) * 3) * (((693 * 2 ^ 312 : Nat) : Int) : Int) = (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591 : Int) * 3 * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH2)) = N3.frac (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591) (((693 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) = (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591 : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH2)) = q11EdgeS001G014082P05AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P05AtanDown ^ 2) 1 4 q11EdgeS001G014082P05AtanH2 q11EdgeS001G014082P05AtanH1 q11EdgeS001G014082P05AtanH2_exact hBridge33
private theorem root158SharedFracBridge_93926fe39d05d440 : q11EdgeS001G014082P05AtanH0 = N3.frac (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457) (((693 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanH0_exact : hsum (-q11EdgeS001G014082P05AtanDown ^ 2) 0 6 = q11EdgeS001G014082P05AtanH0 := by
  have hBridge1 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt2 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge8 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (-1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G014082P05AtanH0 = N3.frac (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_93926fe39d05d440
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G014082P05AtanH1 = N3.frac (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591) (((693 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_1d488339b28b4029
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1185032096230070571025 : Int) * (1922872890795882716328912246021904648471491242752534644215694236371402041172547450641781226670591 : Int) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (-2278666092563820467495325507568126259649689350776618822400900955383121981538151994685905104737964163831963830944225775 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((693 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH1) = N3.frac (-2278666092563820467495325507568126259649689350776618822400900955383121981538151994685905104737964163831963830944225775) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 390 : Nat) : Int) + (-2278666092563820467495325507568126259649689350776618822400900955383121981538151994685905104737964163831963830944225775 : Int) * 1) * (((693 * 2 ^ 390 : Nat) : Int) : Int) = (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457 : Int) * 1 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH1)) = N3.frac (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457) (((693 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) = (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457 : Int) * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G014082P05AtanDown ^ 2)) * q11EdgeS001G014082P05AtanH1)) = q11EdgeS001G014082P05AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G014082P05AtanDown ^ 2) 0 5 q11EdgeS001G014082P05AtanH1 q11EdgeS001G014082P05AtanH0 q11EdgeS001G014082P05AtanH1_exact hBridge33
theorem q11EdgeS001G014082P05AtanP0_exact : (q11EdgeS001G014082P05AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G014082P05AtanP0 := by
  have hBridge1 : q11EdgeS001G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G014082P05AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_fb86295d4af4cd6e : q11EdgeS001G014082P05AtanP1 = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanP1_exact : (q11EdgeS001G014082P05AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G014082P05AtanP1 := by
  have hBridge1 : q11EdgeS001G014082P05AtanP1 = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb86295d4af4cd6e
  have hBridge2 : q11EdgeS001G014082P05AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge10 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1185032096230070571025 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05AtanP0 * (q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1185032096230070571025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1185032096230070571025 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P05AtanP0 * (q11EdgeS001G014082P05AtanDown ^ 2)) = q11EdgeS001G014082P05AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05AtanDown ^ 2) 0 q11EdgeS001G014082P05AtanP0 q11EdgeS001G014082P05AtanP1 q11EdgeS001G014082P05AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d0999e857e6efb1a : q11EdgeS001G014082P05AtanP2 = N3.frac (1404301069095435238072277704451769569550625) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanP2_exact : (q11EdgeS001G014082P05AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G014082P05AtanP2 := by
  have hBridge1 : q11EdgeS001G014082P05AtanP2 = N3.frac (1404301069095435238072277704451769569550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0999e857e6efb1a
  have hBridge2 : q11EdgeS001G014082P05AtanP1 = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_fb86295d4af4cd6e
  have hBridge3 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge10 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1185032096230070571025 : Int) * (1185032096230070571025 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (1404301069095435238072277704451769569550625 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05AtanP1 * (q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (1404301069095435238072277704451769569550625) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1404301069095435238072277704451769569550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (1404301069095435238072277704451769569550625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P05AtanP1 * (q11EdgeS001G014082P05AtanDown ^ 2)) = q11EdgeS001G014082P05AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05AtanDown ^ 2) 1 q11EdgeS001G014082P05AtanP1 q11EdgeS001G014082P05AtanP2 q11EdgeS001G014082P05AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a8036c77f52a7e1d : q11EdgeS001G014082P05AtanP3 = N3.frac (1664141839648292793062855013044744775599189731298230746395640625) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanP3_exact : (q11EdgeS001G014082P05AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G014082P05AtanP3 := by
  have hBridge1 : q11EdgeS001G014082P05AtanP3 = N3.frac (1664141839648292793062855013044744775599189731298230746395640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8036c77f52a7e1d
  have hBridge2 : q11EdgeS001G014082P05AtanP2 = N3.frac (1404301069095435238072277704451769569550625) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_d0999e857e6efb1a
  have hBridge3 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge10 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1404301069095435238072277704451769569550625 : Int) * (1185032096230070571025 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (1664141839648292793062855013044744775599189731298230746395640625 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05AtanP2 * (q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (1664141839648292793062855013044744775599189731298230746395640625) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1664141839648292793062855013044744775599189731298230746395640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (1664141839648292793062855013044744775599189731298230746395640625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P05AtanP2 * (q11EdgeS001G014082P05AtanDown ^ 2)) = q11EdgeS001G014082P05AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05AtanDown ^ 2) 2 q11EdgeS001G014082P05AtanP2 q11EdgeS001G014082P05AtanP3 q11EdgeS001G014082P05AtanP2_exact hBridge19
private theorem root158SharedFracBridge_e58b34b645af0f98 : q11EdgeS001G014082P05AtanP4 = N3.frac (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanP4_exact : (q11EdgeS001G014082P05AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G014082P05AtanP4 := by
  have hBridge1 : q11EdgeS001G014082P05AtanP4 = N3.frac (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e58b34b645af0f98
  have hBridge2 : q11EdgeS001G014082P05AtanP3 = N3.frac (1664141839648292793062855013044744775599189731298230746395640625) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_a8036c77f52a7e1d
  have hBridge3 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge10 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1664141839648292793062855013044744775599189731298230746395640625 : Int) * (1185032096230070571025 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05AtanP3 * (q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P05AtanP3 * (q11EdgeS001G014082P05AtanDown ^ 2)) = q11EdgeS001G014082P05AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05AtanDown ^ 2) 3 q11EdgeS001G014082P05AtanP3 q11EdgeS001G014082P05AtanP4 q11EdgeS001G014082P05AtanP3_exact hBridge19
private theorem root158SharedFracBridge_4159c8501f223182 : q11EdgeS001G014082P05AtanP5 = N3.frac (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanP5_exact : (q11EdgeS001G014082P05AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G014082P05AtanP5 := by
  have hBridge1 : q11EdgeS001G014082P05AtanP5 = N3.frac (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4159c8501f223182
  have hBridge2 : q11EdgeS001G014082P05AtanP4 = N3.frac (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_e58b34b645af0f98
  have hBridge3 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge10 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1972061492662582374699446043918884454781345717579510250499970717501956999164437890625 : Int) * (1185032096230070571025 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05AtanP4 * (q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P05AtanP4 * (q11EdgeS001G014082P05AtanDown ^ 2)) = q11EdgeS001G014082P05AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05AtanDown ^ 2) 4 q11EdgeS001G014082P05AtanP4 q11EdgeS001G014082P05AtanP5 q11EdgeS001G014082P05AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f30a7487360064f6 : q11EdgeS001G014082P05AtanP6 = N3.frac (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanP6_exact : (q11EdgeS001G014082P05AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G014082P05AtanP6 := by
  have hBridge1 : q11EdgeS001G014082P05AtanP6 = N3.frac (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f30a7487360064f6
  have hBridge2 : q11EdgeS001G014082P05AtanP5 = N3.frac (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_4159c8501f223182
  have hBridge3 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hInt4 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (34424295145 : Int) * (34424295145 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1185032096230070571025 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G014082P05AtanDown ^ 2) = (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanDown) := pow_two q11EdgeS001G014082P05AtanDown
  have hBridge10 : (q11EdgeS001G014082P05AtanDown ^ 2) = N3.frac (1185032096230070571025) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2336956164544541925976036090062305763506950312696411079564921651472337041543158290541920173369240244140625 : Int) * (1185032096230070571025 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G014082P05AtanP5 * (q11EdgeS001G014082P05AtanDown ^ 2)) = N3.frac (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G014082P05AtanP5 * (q11EdgeS001G014082P05AtanDown ^ 2)) = q11EdgeS001G014082P05AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G014082P05AtanDown ^ 2) 5 q11EdgeS001G014082P05AtanP5 q11EdgeS001G014082P05AtanP6 q11EdgeS001G014082P05AtanP5_exact hBridge19
def q11EdgeS001G014082P05AtanSeries : QI := ⟨((236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Rat) / (9009 * 2 ^ 507)), ((236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G014082P05AtanShifted : QI := ⟨((236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Rat) / (9009 * 2 ^ 507)), ((236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Rat) / (9009 * 2 ^ 507))⟩
def q11EdgeS001G014082P05AtanPositive : QI := ⟨((542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971 : Rat) / (859165191650390625 * 2 ^ 507)), ((542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597 : Rat) / (859165191650390625 * 2 ^ 507))⟩
def q11EdgeS001G014082P05AtanValue : QI := ⟨((1658350008569 : Rat) / 1099511627776), ((1658350008571 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_df5b82be5adec9a8 : q11EdgeS001G014082P05AtanSeries.lo = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_97ac4bcce886be66 : q11EdgeS001G014082P05AtanSeries.hi = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanSeries_exact : atser q11EdgeS001G014082P05AtanRatio = q11EdgeS001G014082P05AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G014082P05AtanRatio q11EdgeS001G014082P05AtanDown q11EdgeS001G014082P05AtanUp q11EdgeS001G014082P05AtanH0 q11EdgeS001G014082P05AtanP6 q11EdgeS001G014082P05AtanSeries
    q11EdgeS001G014082P05AtanDown_exact q11EdgeS001G014082P05AtanUp_exact q11EdgeS001G014082P05AtanH0_exact q11EdgeS001G014082P05AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P05AtanDown = N3.frac (34424295145) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G014082P05AtanUp = N3.frac (68848590291) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G014082P05AtanH0 = N3.frac (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457) (((693 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_93926fe39d05d440
  have hBridge7 : q11EdgeS001G014082P05AtanP6 = N3.frac (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_f30a7487360064f6
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt10 : (0 : Int) * 549755813888 ≤ (34424295145 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34424295145 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G014082P05AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (34424295145 : Int) * (1745279112729924121555504661014001433223246906772906871794441808109723130027906133042759631831917814337223600795143677457 : Int) * (((693 * 2 ^ 429 : Nat) : Int) : Int) = (60080003287018634633881548950169160314730060193958845644250540572896563572313852810219594471473475872127897793631682635460451046265 : Int) * 549755813888 * ((693 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanH0) = N3.frac (60080003287018634633881548950169160314730060193958845644250540572896563572313852810219594471473475872127897793631682635460451046265) (((693 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (34424295145 : Int) * (2769368062468004243136415513534538873228164654460676098292807477263683283271954558639762213999376579428544663639844004150390625 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (95333543547535375184840308135269708323482078991811254803878635227987910333156405027643384187333190216248756938952739980631651842041015625 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanP6) = N3.frac (95333543547535375184840308135269708323482078991811254803878635227987910333156405027643384187333190216248756938952739980631651842041015625) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (95333543547535375184840308135269708323482078991811254803878635227987910333156405027643384187333190216248756938952739980631651842041015625 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (95333543547535375184840308135269708323482078991811254803878635227987910333156405027643384187333190216248756938952739980631651842041015625 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanP6) / (13 : Rat)) = N3.frac (95333543547535375184840308135269708323482078991811254803878635227987910333156405027643384187333190216248756938952739980631651842041015625) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((60080003287018634633881548950169160314730060193958845644250540572896563572313852810219594471473475872127897793631682635460451046265 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (95333543547535375184840308135269708323482078991811254803878635227987910333156405027643384187333190216248756938952739980631651842041015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanH0) - ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanP6) / (13 : Rat))) = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((60080003287018634633881548950169160314730060193958845644250540572896563572313852810219594471473475872127897793631682635460451046265 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (95333543547535375184840308135269708323482078991811254803878635227987910333156405027643384187333190216248756938952739980631651842041015625 : Int) * ((693 * 2 ^ 429 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (236054868452678073850078448129866751213894047386426121346377350632372068369369063290312987001200757162064965185839859739639572629729856702138166227184834205 : Int) * ((693 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanH0) + ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanP6) / (13 : Rat))) = N3.frac (236054868452678073850078448129866751213894047386426121346377350632372068369369063290312987001200757162064965185839859739639572629729856702138166227184834205) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((68848590291 : Int) * 549755813888 - (34424295145 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge43 : (q11EdgeS001G014082P05AtanUp - q11EdgeS001G014082P05AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((236054868452678073850078448129866751213894047386426121346377350632372068369369063290312987001200757162064965185839859739639572629729856702138166227184834205 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 507 : Nat) : Int)) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanH0) + ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P05AtanUp - q11EdgeS001G014082P05AtanDown)) = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G014082P05AtanSeries.lo = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df5b82be5adec9a8
  have hBridge52 : q11EdgeS001G014082P05AtanSeries.hi = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97ac4bcce886be66
  have hInt53 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanH0) - ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanP6) / (13 : Rat))) = q11EdgeS001G014082P05AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanH0) + ((q11EdgeS001G014082P05AtanDown * q11EdgeS001G014082P05AtanP6) / (13 : Rat))) + (q11EdgeS001G014082P05AtanUp - q11EdgeS001G014082P05AtanDown)) = q11EdgeS001G014082P05AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_3b894d9e7b75dd3e : q11EdgeS001G014082P05AtanShifted.lo = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_094ae95356934ac6 : q11EdgeS001G014082P05AtanShifted.hi = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanShifted_exact : atanS q11EdgeS001G014082P05AtanReduced = q11EdgeS001G014082P05AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G014082P05AtanReduced q11EdgeS001G014082P05AtanRatio q11EdgeS001G014082P05AtanIndex q11EdgeS001G014082P05AtanSeries q11EdgeS001G014082P05AtanShifted
    q11EdgeS001G014082P05AtanIndex_exact q11EdgeS001G014082P05AtanRatio_exact q11EdgeS001G014082P05AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P05AtanSeries.lo = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_df5b82be5adec9a8
  have hBridge5 : q11EdgeS001G014082P05AtanSeries.hi = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_97ac4bcce886be66
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G014082P05AtanSeries.lo) = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) + (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * 1) * (((9009 * 2 ^ 507 : Nat) : Int) : Int) = (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * 1 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G014082P05AtanSeries.hi) = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G014082P05AtanShifted.lo = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b894d9e7b75dd3e
  have hBridge17 : q11EdgeS001G014082P05AtanShifted.hi = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_094ae95356934ac6
  have hInt18 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G014082P05AtanSeries.lo) = q11EdgeS001G014082P05AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) = (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G014082P05AtanSeries.hi) = q11EdgeS001G014082P05AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G014082P05AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_e7d33f97a14d4d08 : q11EdgeS001G014082P05AtanPositive.lo = N3.frac (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_20d939228b3cadcd : q11EdgeS001G014082P05AtanPositive.hi = N3.frac (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS001G014082P05AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G014082P05AtanPositive_exact : atanP q11EdgeS001G014082P05AtanMagnitude = q11EdgeS001G014082P05AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G014082P05AtanMagnitude q11EdgeS001G014082P05AtanReduced q11EdgeS001G014082P05AtanShifted q11EdgeS001G014082P05AtanPositive
    q11EdgeS001G014082P05AtanReduced_exact q11EdgeS001G014082P05AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P05AtanMagnitude = N3.frac (9560040981783864293) (598625178750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt7 : (1 : Int) * 598625178750000000 < (9560040981783864293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8961415803033864292 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G014082P05AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G014082P05AtanShifted.lo = N3.frac (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_3b894d9e7b75dd3e
  have hBridge24 : q11EdgeS001G014082P05AtanShifted.hi = N3.frac (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557) (((9009 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_094ae95356934ac6
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (236054868456111158895219655895066557054129232353282703459081052426572525528703166561190339109558159222916893795236695777539078521534677358009102282156070557 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971 : Int) * 100000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P05AtanShifted.hi) = N3.frac (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 507 : Nat) : Int) - (236054868452677941717787091245836745025226971902610385000215867981972910193580637299069265246423388848334481542038220018862455241232243546668713158337177955 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) = (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597 : Int) * 200000000000000000000 * ((9009 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P05AtanShifted.lo) = N3.frac (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G014082P05AtanPositive.lo = N3.frac (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7d33f97a14d4d08
  have hBridge46 : q11EdgeS001G014082P05AtanPositive.hi = N3.frac (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20d939228b3cadcd
  have hInt47 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G014082P05AtanShifted.hi) = q11EdgeS001G014082P05AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) = (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G014082P05AtanShifted.lo) = q11EdgeS001G014082P05AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G014082P05AtanValue_exact : atanI q11EdgeS001G014082P05AtanArgument = q11EdgeS001G014082P05AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G014082P05AtanArgument q11EdgeS001G014082P05AtanMagnitude q11EdgeS001G014082P05AtanPositive q11EdgeS001G014082P05AtanValue
    q11EdgeS001G014082P05AtanMagnitude_exact q11EdgeS001G014082P05AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P05AtanArgument = N3.frac (9560040981783864293) (598625178750000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (598625178750000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 598625178749999999 rfl
  have hInt7 : (0 : Int) * 598625178750000000 ≤ (9560040981783864293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9560040981783864293 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G014082P05AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G014082P05AtanPositive.lo = N3.frac (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_e7d33f97a14d4d08
  have hBridge10 : q11EdgeS001G014082P05AtanPositive.hi = N3.frac (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597) (((859165191650390625 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_20d939228b3cadcd
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1658350008569 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) ≤ (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 183333651087670135993947983225043331795334063964020383803234933716304209021224550215338837855759372184987050294827191850157436736226350244304504040418385742201263275114496 rfl
  have hInt13 : (542951260951020818250452071460578484336834484864548730407733080215608355135210080767308500623856830859915959707280511511943779052367853075619646391331611170170988030569971 : Int) * 1099511627776 < ((1658350008569 : Int)+1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 176651407341728571366267177648001599385326680577019297452318922914287458115124486221958284480227817167702624232824037150355725668825914233447408863056814257798736724885503 rfl
  have hBridge14 : (rdn q11EdgeS001G014082P05AtanPositive.lo) = N3.frac (1658350008569) 1099511627776 := root129_rdn_cert (1658350008569 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1658350008571 : Int)-1) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) < (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 183347508141663107440545973666522283612667707275453630773442931913367747962344101744425681503893407600291278225480655144711991548985896032766815851857727210190240871350271 rfl
  have hInt17 : (542951260951348235356728216373356677903857715329202986899084189766846689464408318310475141693373297643071989944547765474633266479905557025201030441025757971723871130243597 : Int) * 1099511627776 ≤ (1658350008571 : Int) * ((859165191650390625 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 176637550287735599919669187206522647567993037265586050482110924717223919174004934692871440832093781752398396302170573855801170856066368444985097051617472789809759128649728 rfl
  have hBridge18 : (rup q11EdgeS001G014082P05AtanPositive.hi) = N3.frac (1658350008571) 1099511627776 := root129_rup_cert (1658350008571 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G014082P05AtanValue.lo = N3.frac (1658350008569) (1099511627776) := rfl
  have hBridge20 : q11EdgeS001G014082P05AtanValue.hi = N3.frac (1658350008571) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1658350008569 : Int) * 1099511627776 = (1658350008569 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G014082P05AtanPositive.lo) = q11EdgeS001G014082P05AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1658350008571 : Int) * 1099511627776 = (1658350008571 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G014082P05AtanPositive.hi) = q11EdgeS001G014082P05AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G014082P05 : EV := ⟨⟨((-806430146033 : Rat) / 1099511627776), ((-806430146031 : Rat) / 1099511627776)⟩, ⟨((467533627491 : Rat) / 1099511627776), ((116883406873 : Rat) / 274877906944)⟩, ⟨((1658350008569 : Rat) / 1099511627776), ((1658350008571 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS001G014082P05AtU_exact : edge q11EdgeS001G014082P05U q11EdgeS001G014082Y = q11EdgeS001G014082P05 := by
  refine q11Edge082_exact q11EdgeS001G014082P05U q11EdgeS001G014082Y q11EdgeS001G014082P05LogArgument q11EdgeS001G014082P05AtanArgument q11EdgeS001G014082P05LogValue q11EdgeS001G014082P05AtanValue q11EdgeS001G014082P05
    q11EdgeS001G014082P05LogArgument_exact q11EdgeS001G014082P05AtanArgument_exact q11EdgeS001G014082P05LogValue_exact q11EdgeS001G014082P05AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G014082P05U = N3.frac (9560040981783864293) (6260933494163222500) := rfl
  have hBridge5 : q11EdgeS001G014082Y = N3.frac (239450071500000) (2504373397665289) := rfl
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
  have hInt17 : 0 < (6260933494163222500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6260933494163222499 rfl
  have hInt18 : (0 : Int) * 6260933494163222500 ≤ (9560040981783864293 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9560040981783864293 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G014082P05U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (2504373397665289 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2504373397665288 rfl
  have hInt22 : (0 : Int) * 2504373397665289 ≤ (239450071500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239450071500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G014082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G014082P05LogValue.lo = N3.frac (467533627491) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G014082P05LogValue.hi = N3.frac (116883406873) (137438953472) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (467533627491 : Int) * (1099511627776 : Int) = (467533627491 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.lo) = N3.frac (467533627491) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (116883406873 : Int) * (274877906944 : Int) = (116883406873 : Int) * 2 * 137438953472 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.hi) = N3.frac (116883406873) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G014082P05AtanValue.lo = N3.frac (1658350008569) (1099511627776) := rfl
  have hBridge37 : q11EdgeS001G014082P05AtanValue.hi = N3.frac (1658350008571) (1099511627776) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((467533627491 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-631978000285 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.lo) - (1 : Rat)) = N3.frac (-631978000285) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1376793835512936833201733632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (9560040981783864293 : Int) * (-631978000285 : Int) * (1376793835512936833201733632000 : Int) = (-1208347116462082933593991064701 : Int) * 6260933494163222500 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.lo) - (1 : Rat))) = N3.frac (-1208347116462082933593991064701) (1376793835512936833201733632000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (239450071500000 : Int) * (1658350008569 : Int) * (86049614719558552075108352 : Int) = (12409125878871020708859375 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.lo) = N3.frac (12409125878871020708859375) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1376793835512936833201733632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1376793835512936833201733632000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-1208347116462082933593991064701 : Int) * 86049614719558552075108352 + (12409125878871020708859375 : Int) * 1376793835512936833201733632000) * (1376793835512936833201733632000 : Int) = (-1009801102400146602252241064701 : Int) * 1376793835512936833201733632000 * 86049614719558552075108352 := rfl
  have hBridge57 : ((q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.lo)) = N3.frac (-1009801102400146602252241064701) (1376793835512936833201733632000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((116883406873 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-157994500071 : Int) * 274877906944 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.hi) - (1 : Rat)) = N3.frac (-157994500071) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (6260933494163222500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (9560040981783864293 : Int) * (-157994500071 : Int) * (1720992294391171041502167040000 : Int) = (-1510433895575213656747042864803 : Int) * 6260933494163222500 * 274877906944 := rfl
  have hBridge67 : (q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.hi) - (1 : Rat))) = N3.frac (-1510433895575213656747042864803) (1720992294391171041502167040000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (2504373397665289 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (239450071500000 : Int) * (1658350008571 : Int) * (86049614719558552075108352 : Int) = (12409125878885986338328125 : Int) * 2504373397665289 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.hi) = N3.frac (12409125878885986338328125) (86049614719558552075108352) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (86049614719558552075108352 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1720992294391171041502167040000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1510433895575213656747042864803 : Int) * 86049614719558552075108352 + (12409125878885986338328125 : Int) * 1720992294391171041502167040000) * (1720992294391171041502167040000 : Int) = (-1262251377997493929980480364803 : Int) * 1720992294391171041502167040000 * 86049614719558552075108352 := rfl
  have hBridge77 : ((q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.hi)) = N3.frac (-1262251377997493929980480364803) (1720992294391171041502167040000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1376793835512936833201733632000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-806430146033 : Int) * 1376793835512936833201733632000 ≤ (-1009801102400146602252241064701 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 47380716181415009179637121024 rfl
  have hInt80 : (-1009801102400146602252241064701 : Int) * 1099511627776 < ((-806430146033 : Int)+1) * 1376793835512936833201733632000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1329413119331521824022096510975 rfl
  have hBridge81 : (rdn ((q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.lo))) = N3.frac (-806430146033) 1099511627776 := root129_rdn_cert (-806430146033 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1720992294391171041502167040000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-806430146031 : Int)-1) * 1720992294391171041502167040000 < (-1262251377997493929980480364803 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1295175328564764900704357711871 rfl
  have hInt84 : (-1262251377997493929980480364803 : Int) * 1099511627776 ≤ (-806430146031 : Int) * 1720992294391171041502167040000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 425816965826406140797809328128 rfl
  have hBridge85 : (rup ((q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.hi))) = N3.frac (-806430146031) 1099511627776 := root129_rup_cert (-806430146031 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G014082P05.g.lo = N3.frac (-806430146033) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-806430146033 : Int) * 1099511627776 = (-806430146033 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.lo) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.lo))) = q11EdgeS001G014082P05.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G014082P05.g.hi = N3.frac (-806430146031) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-806430146031 : Int) * 1099511627776 = (-806430146031 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G014082P05U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.hi) - (1 : Rat))) + (q11EdgeS001G014082Y * q11EdgeS001G014082P05AtanValue.hi))) = q11EdgeS001G014082P05.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G014082P05.l.lo = N3.frac (467533627491) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (467533627491 : Int) * 1099511627776 = (467533627491 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.lo) = q11EdgeS001G014082P05.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G014082P05.l.hi = N3.frac (116883406873) (274877906944) := rfl
  have hInt102 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (116883406873 : Int) * 274877906944 = (116883406873 : Int) * 274877906944 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G014082P05LogValue.hi) = q11EdgeS001G014082P05.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G014082P05.a.lo = N3.frac (1658350008569) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1658350008569 : Int) * 1099511627776 = (1658350008569 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS001G014082P05AtanValue.lo = q11EdgeS001G014082P05.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G014082P05.a.hi = N3.frac (1658350008571) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1658350008571 : Int) * 1099511627776 = (1658350008571 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS001G014082P05AtanValue.hi = q11EdgeS001G014082P05.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G014082P05_exact : edge (q11EdgeS001G014082X - pinnedEdge 5) q11EdgeS001G014082Y = q11EdgeS001G014082P05 := by
  rw [q11EdgeS001G014082P05U_exact]
  exact q11EdgeS001G014082P05AtU_exact

end Li2Lean.P0.Q11Data
end
