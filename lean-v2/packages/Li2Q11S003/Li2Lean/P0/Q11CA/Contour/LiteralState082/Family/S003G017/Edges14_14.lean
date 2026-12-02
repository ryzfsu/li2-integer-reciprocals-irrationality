/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G017.Coordinates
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
def q11EdgeS003G017082E0U : Rat := ((12019693141348611356609 : Rat) / 5081936475708313205000)
def q11EdgeS003G017082E0LogArgument : Rat := ((146621438573492675336639834515694767367978881 : Rat) / 25826078343134631049929012346377372025000000)
def q11EdgeS003G017082E0AtanArgument : Rat := ((12019693141348611356609 : Rat) / 1465747372950000000000)
theorem q11EdgeS003G017082E0U_exact : q11EdgeS003G017082X = q11EdgeS003G017082E0U := by
  have hBridge1 : q11EdgeS003G017082X = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082E0U = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12019693141348611356609 : Int) * 5081936475708313205000 = (12019693141348611356609 : Int) * 5081936475708313205000 := rfl
  have hBridge6 : q11EdgeS003G017082X = q11EdgeS003G017082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS003G017082E0LogArgument_exact : q11EdgeS003G017082E0U ^ 2 + q11EdgeS003G017082Y ^ 2 = q11EdgeS003G017082E0LogArgument := by
  have hBridge1 : q11EdgeS003G017082E0U = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hInt2 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (12019693141348611356609 : Int) * (12019693141348611356609 : Int) * (25826078343134631049929012346377372025000000 : Int) = (144473023212182848944937334515694767367978881 : Int) * 5081936475708313205000 * 5081936475708313205000 := rfl
  have hBridge6 : (q11EdgeS003G017082E0U * q11EdgeS003G017082E0U) = N3.frac (144473023212182848944937334515694767367978881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0U ^ 2) = (q11EdgeS003G017082E0U * q11EdgeS003G017082E0U) := pow_two q11EdgeS003G017082E0U
  have hBridge8 : (q11EdgeS003G017082E0U ^ 2) = N3.frac (144473023212182848944937334515694767367978881) (25826078343134631049929012346377372025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt10 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (293149474590000000 : Int) * (293149474590000000 : Int) * (1033043133725385241997160493855094881 : Int) = (85936614452393055668100000000000000 : Int) * 1016387295141662641 * 1016387295141662641 := rfl
  have hBridge14 : (q11EdgeS003G017082Y * q11EdgeS003G017082Y) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G017082Y ^ 2) = (q11EdgeS003G017082Y * q11EdgeS003G017082Y) := pow_two q11EdgeS003G017082Y
  have hBridge16 : (q11EdgeS003G017082Y ^ 2) = N3.frac (85936614452393055668100000000000000) (1033043133725385241997160493855094881) := hBridge15.trans hBridge14
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1033043133725385241997160493855094881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((144473023212182848944937334515694767367978881 : Int) * 1033043133725385241997160493855094881 + (85936614452393055668100000000000000 : Int) * 25826078343134631049929012346377372025000000) * (25826078343134631049929012346377372025000000 : Int) = (146621438573492675336639834515694767367978881 : Int) * 25826078343134631049929012346377372025000000 * 1033043133725385241997160493855094881 := rfl
  have hBridge21 : ((q11EdgeS003G017082E0U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = N3.frac (146621438573492675336639834515694767367978881) (25826078343134631049929012346377372025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G017082E0LogArgument = N3.frac (146621438573492675336639834515694767367978881) (25826078343134631049929012346377372025000000) := rfl
  have hInt23 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (146621438573492675336639834515694767367978881 : Int) * 25826078343134631049929012346377372025000000 = (146621438573492675336639834515694767367978881 : Int) * 25826078343134631049929012346377372025000000 := rfl
  have hBridge26 : ((q11EdgeS003G017082E0U ^ 2) + (q11EdgeS003G017082Y ^ 2)) = q11EdgeS003G017082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G017082E0AtanArgument_exact : q11EdgeS003G017082E0U / q11EdgeS003G017082Y = q11EdgeS003G017082E0AtanArgument := by
  have hBridge1 : q11EdgeS003G017082E0U = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge2 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
  have hInt3 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (293149474590000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (12019693141348611356609 : Int) * 1016387295141662641 * (1465747372950000000000 : Int) = (12019693141348611356609 : Int) * 5081936475708313205000 * (293149474590000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G017082E0U / q11EdgeS003G017082Y) = N3.frac (12019693141348611356609) (1465747372950000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G017082E0AtanArgument = N3.frac (12019693141348611356609) (1465747372950000000000) := rfl
  have hInt10 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (12019693141348611356609 : Int) * 1465747372950000000000 = (12019693141348611356609 : Int) * 1465747372950000000000 := rfl
  have hBridge13 : (q11EdgeS003G017082E0U / q11EdgeS003G017082Y) = q11EdgeS003G017082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G017082E0LogK : Int := 3
def q11EdgeS003G017082E0LogDown : Rat := ((97534635371 : Rat) / 137438953472)
def q11EdgeS003G017082E0LogUp : Rat := ((780277082969 : Rat) / 1099511627776)
def q11EdgeS003G017082E0LogY : Rat := ((-39904318101 : Rat) / 234973588843)
theorem q11EdgeS003G017082E0LogK_exact : logRed q11EdgeS003G017082E0LogArgument = q11EdgeS003G017082E0LogK := by
  have hBridge1 : q11EdgeS003G017082E0LogArgument = N3.frac (146621438573492675336639834515694767367978881) (25826078343134631049929012346377372025000000) := rfl
  have hInt2 : (25826078343134631049929012346377372025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-5124328098011465088931695152008112066436479 : Int) * 146621438573492675336639834515694767367978881 + (29092158223578648045725551538548852838700408 : Int) * 25826078343134631049929012346377372025000000 = 1 := rfl
  have hBridge4 : q11EdgeS003G017082E0LogArgument.num = (146621438573492675336639834515694767367978881 : Int) ∧ q11EdgeS003G017082E0LogArgument.den = (25826078343134631049929012346377372025000000 : Nat) := N3.canonical hInt2 (-5124328098011465088931695152008112066436479) (29092158223578648045725551538548852838700408) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 146 ≤ 146621438573492675336639834515694767367978881 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (146621438573492675336639834515694767367978881 : Nat) < 2 ^ (146 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 146621438573492675336639834515694767367978881 = 146 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 144 ≤ 25826078343134631049929012346377372025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (25826078343134631049929012346377372025000000 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 25826078343134631049929012346377372025000000 = 144 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (103304313372538524199716049385509488100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (146621438573492675336639834515694767367978881 : Int) * 1 * (103304313372538524199716049385509488100000000 : Int) = (146621438573492675336639834515694767367978881 : Int) * 25826078343134631049929012346377372025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G017082E0LogArgument / pow2z (2 : Int)) = N3.frac (146621438573492675336639834515694767367978881) (103304313372538524199716049385509488100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (103304313372538524199716049385509488100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 103304313372538524199716049385509488099999999 rfl
  have hInt41 : (4 : Int) * 103304313372538524199716049385509488100000000 < (146621438573492675336639834515694767367978881 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26647062230323929211055306005046349703936642 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G017082E0LogArgument / pow2z (2 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (146 : Int) - 144 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G017082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G017082E0LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 146621438573492675336639834515694767367978881 : Int) - (Nat.log2 25826078343134631049929012346377372025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G017082E0LogArgument (2) he hBridge42
theorem q11EdgeS003G017082E0LogDown_exact : rdn (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK) = q11EdgeS003G017082E0LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogArgument = N3.frac (146621438573492675336639834515694767367978881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206608626745077048399432098771018976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146621438573492675336639834515694767367978881 : Int) * 1 * (206608626745077048399432098771018976200000000 : Int) = (146621438573492675336639834515694767367978881 : Int) * 25826078343134631049929012346377372025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK) = N3.frac (146621438573492675336639834515694767367978881) (206608626745077048399432098771018976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206608626745077048399432098771018976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (780277082968 : Int) * 206608626745077048399432098771018976200000000 ≤ (146621438573492675336639834515694767367978881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 126698985485721885758077762022289265900998656 rfl
  have hInt18 : (146621438573492675336639834515694767367978881 : Int) * 1099511627776 < ((780277082968 : Int)+1) * 206608626745077048399432098771018976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 79909641259355162641354336748729710299001343 rfl
  have hBridge19 : (rdn (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK)) = N3.frac (780277082968) 1099511627776 := root129_rdn_cert (780277082968 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082E0LogDown = N3.frac (97534635371) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780277082968 : Int) * 137438953472 = (97534635371 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK)) = q11EdgeS003G017082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082E0LogUp_exact : rup (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK) = q11EdgeS003G017082E0LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hInt3 : ((2 : Int) ^ 3) = 8 := rfl
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G017082E0LogK = pow2z (3 : Int) := by simp only [q11EdgeS003G017082E0LogK]
  have hBridge8 : pow2z q11EdgeS003G017082E0LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogArgument = N3.frac (146621438573492675336639834515694767367978881) (25826078343134631049929012346377372025000000) := rfl
  have hInt10 : (25826078343134631049929012346377372025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (206608626745077048399432098771018976200000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (146621438573492675336639834515694767367978881 : Int) * 1 * (206608626745077048399432098771018976200000000 : Int) = (146621438573492675336639834515694767367978881 : Int) * 25826078343134631049929012346377372025000000 * (8 : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK) = N3.frac (146621438573492675336639834515694767367978881) (206608626745077048399432098771018976200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (206608626745077048399432098771018976200000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((780277082969 : Int)-1) * 206608626745077048399432098771018976200000000 < (146621438573492675336639834515694767367978881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 126698985485721885758077762022289265900998655 rfl
  have hInt18 : (146621438573492675336639834515694767367978881 : Int) * 1099511627776 ≤ (780277082969 : Int) * 206608626745077048399432098771018976200000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 79909641259355162641354336748729710299001344 rfl
  have hBridge19 : (rup (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK)) = N3.frac (780277082969) 1099511627776 := root129_rup_cert (780277082969 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G017082E0LogUp = N3.frac (780277082969) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780277082969 : Int) * 1099511627776 = (780277082969 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G017082E0LogArgument / pow2z q11EdgeS003G017082E0LogK)) = q11EdgeS003G017082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G017082E0LogY_exact : logCoordinate q11EdgeS003G017082E0LogDown = q11EdgeS003G017082E0LogY := by
  have hBridge1 : q11EdgeS003G017082E0LogDown = N3.frac (97534635371) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((97534635371 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-39904318101 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS003G017082E0LogDown - (1 : Rat)) = N3.frac (-39904318101) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((97534635371 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (234973588843 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS003G017082E0LogDown + (1 : Rat)) = N3.frac (234973588843) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-39904318101 : Int) * 137438953472 * (234973588843 : Int) = (-39904318101 : Int) * 137438953472 * (234973588843 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G017082E0LogDown - (1 : Rat)) / (q11EdgeS003G017082E0LogDown + (1 : Rat))) = N3.frac (-39904318101) (234973588843) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G017082E0LogDown = ((q11EdgeS003G017082E0LogDown - (1 : Rat)) / (q11EdgeS003G017082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G017082E0LogDown = N3.frac (-39904318101) (234973588843) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt23 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-39904318101 : Int) * 234973588843 = (-39904318101 : Int) * 234973588843 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G017082E0LogDown = q11EdgeS003G017082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G017082E0LogH0 : Rat := ((28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644 : Rat) / 28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695)
def q11EdgeS003G017082E0LogH1 : Rat := ((520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447 : Rat) / 1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165)
def q11EdgeS003G017082E0LogH2 : Rat := ((1890444392786088345057454743676924933639998527928789335872990770229664 : Rat) / 9257143371609481252603002896005507641670553162738708532447783341639695)
def q11EdgeS003G017082E0LogH3 : Rat := ((4900380654923743156425505645558145449581241345 : Rat) / 33532727946729103120990388583191341349534317211)
def q11EdgeS003G017082E0LogH4 : Rat := ((621669653419303521080948 : Rat) / 5466046157922162193786251)
def q11EdgeS003G017082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082E0LogP1 : Rat := ((1592354603105796246201 : Rat) / 55212587453759214078649)
def q11EdgeS003G017082E0LogP2 : Rat := ((2535593182032217888247760072116222606932401 : Rat) / 3048429813339009374635489871199212849957665201)
def q11EdgeS003G017082E0LogP3 : Rat := ((4037563475012675289202117888493015348197853844200945345560058601 : Rat) / 168311697665626931865509143563736502575828239322521973317232424393449)
def q11EdgeS003G017082E0LogP4 : Rat := ((6429232784768268039559954723582589864034133640181432064914882436147907384983383624801 : Rat) / 9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401)
def q11EdgeS003G017082E0LogP5 : Rat := ((10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001 : Rat) / 513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249)
def q11EdgeS003G017082E0LogP6 : Rat := ((16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201 : Rat) / 28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601)
theorem q11EdgeS003G017082E0LogH6_exact : hsum (q11EdgeS003G017082E0LogY ^ 2) 6 0 = q11EdgeS003G017082E0LogH6 := by
  have hBridge1 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt2 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge6 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge8 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G017082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G017082E0LogH5_exact : hsum (q11EdgeS003G017082E0LogY ^ 2) 5 1 = q11EdgeS003G017082E0LogH5 := by
  have hBridge1 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt2 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge6 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge8 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E0LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1592354603105796246201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 55212587453759214078649 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH6)) = q11EdgeS003G017082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 5 0 q11EdgeS003G017082E0LogH6 q11EdgeS003G017082E0LogH5 q11EdgeS003G017082E0LogH6_exact hBridge32
theorem q11EdgeS003G017082E0LogH4_exact : hsum (q11EdgeS003G017082E0LogY ^ 2) 4 2 = q11EdgeS003G017082E0LogH4 := by
  have hBridge1 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt2 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge6 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge8 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogH4 = N3.frac (621669653419303521080948) (5466046157922162193786251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E0LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (607338461991351354865139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1592354603105796246201 : Int) * (1 : Int) * (607338461991351354865139 : Int) = (1592354603105796246201 : Int) * 55212587453759214078649 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH5) = N3.frac (1592354603105796246201) (607338461991351354865139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (607338461991351354865139 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5466046157922162193786251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 607338461991351354865139 + (1592354603105796246201 : Int) * 9) * (5466046157922162193786251 : Int) = (621669653419303521080948 : Int) * 9 * 607338461991351354865139 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH5)) = N3.frac (621669653419303521080948) (5466046157922162193786251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5466046157922162193786251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5466046157922162193786251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (621669653419303521080948 : Int) * 5466046157922162193786251 = (621669653419303521080948 : Int) * 5466046157922162193786251 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH5)) = q11EdgeS003G017082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 4 1 q11EdgeS003G017082E0LogH5 q11EdgeS003G017082E0LogH4 q11EdgeS003G017082E0LogH5_exact hBridge32
theorem q11EdgeS003G017082E0LogH3_exact : hsum (q11EdgeS003G017082E0LogY ^ 2) 3 3 = q11EdgeS003G017082E0LogH3 := by
  have hBridge1 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt2 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge6 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge8 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogH3 = N3.frac (4900380654923743156425505645558145449581241345) (33532727946729103120990388583191341349534317211) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E0LogH4 = N3.frac (621669653419303521080948) (5466046157922162193786251) := rfl
  have hInt19 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5466046157922162193786251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33532727946729103120990388583191341349534317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1592354603105796246201 : Int) * (621669653419303521080948 : Int) * (33532727946729103120990388583191341349534317211 : Int) = (109990948248156996284021562245096685362053172 : Int) * 55212587453759214078649 * 5466046157922162193786251 := rfl
  have hBridge23 : ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH4) = N3.frac (109990948248156996284021562245096685362053172) (33532727946729103120990388583191341349534317211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33532727946729103120990388583191341349534317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33532727946729103120990388583191341349534317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33532727946729103120990388583191341349534317211 + (109990948248156996284021562245096685362053172 : Int) * 7) * (33532727946729103120990388583191341349534317211 : Int) = (4900380654923743156425505645558145449581241345 : Int) * 7 * 33532727946729103120990388583191341349534317211 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH4)) = N3.frac (4900380654923743156425505645558145449581241345) (33532727946729103120990388583191341349534317211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33532727946729103120990388583191341349534317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33532727946729103120990388583191341349534317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (4900380654923743156425505645558145449581241345 : Int) * 33532727946729103120990388583191341349534317211 = (4900380654923743156425505645558145449581241345 : Int) * 33532727946729103120990388583191341349534317211 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH4)) = q11EdgeS003G017082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 3 2 q11EdgeS003G017082E0LogH4 q11EdgeS003G017082E0LogH3 q11EdgeS003G017082E0LogH4_exact hBridge32
theorem q11EdgeS003G017082E0LogH2_exact : hsum (q11EdgeS003G017082E0LogY ^ 2) 2 4 = q11EdgeS003G017082E0LogH2 := by
  have hBridge1 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt2 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge6 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge8 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogH2 = N3.frac (1890444392786088345057454743676924933639998527928789335872990770229664) (9257143371609481252603002896005507641670553162738708532447783341639695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E0LogH3 = N3.frac (4900380654923743156425505645558145449581241345) (33532727946729103120990388583191341349534317211) := rfl
  have hInt19 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33532727946729103120990388583191341349534317211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1851428674321896250520600579201101528334110632547741706489556668327939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1592354603105796246201 : Int) * (4900380654923743156425505645558145449581241345 : Int) * (1851428674321896250520600579201101528334110632547741706489556668327939 : Int) = (7803143692838418907370832895164681061177579076209525876686820380345 : Int) * 55212587453759214078649 * 33532727946729103120990388583191341349534317211 := rfl
  have hBridge23 : ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH3) = N3.frac (7803143692838418907370832895164681061177579076209525876686820380345) (1851428674321896250520600579201101528334110632547741706489556668327939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1851428674321896250520600579201101528334110632547741706489556668327939 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (9257143371609481252603002896005507641670553162738708532447783341639695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1851428674321896250520600579201101528334110632547741706489556668327939 + (7803143692838418907370832895164681061177579076209525876686820380345 : Int) * 5) * (9257143371609481252603002896005507641670553162738708532447783341639695 : Int) = (1890444392786088345057454743676924933639998527928789335872990770229664 : Int) * 5 * 1851428674321896250520600579201101528334110632547741706489556668327939 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH3)) = N3.frac (1890444392786088345057454743676924933639998527928789335872990770229664) (9257143371609481252603002896005507641670553162738708532447783341639695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9257143371609481252603002896005507641670553162738708532447783341639695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (9257143371609481252603002896005507641670553162738708532447783341639695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1890444392786088345057454743676924933639998527928789335872990770229664 : Int) * 9257143371609481252603002896005507641670553162738708532447783341639695 = (1890444392786088345057454743676924933639998527928789335872990770229664 : Int) * 9257143371609481252603002896005507641670553162738708532447783341639695 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH3)) = q11EdgeS003G017082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 2 3 q11EdgeS003G017082E0LogH3 q11EdgeS003G017082E0LogH2 q11EdgeS003G017082E0LogH3_exact hBridge32
theorem q11EdgeS003G017082E0LogH1_exact : hsum (q11EdgeS003G017082E0LogY ^ 2) 1 5 = q11EdgeS003G017082E0LogH1 := by
  have hBridge1 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt2 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge6 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge8 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogH1 = N3.frac (520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447) (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E0LogH2 = N3.frac (1890444392786088345057454743676924933639998527928789335872990770229664) (9257143371609481252603002896005507641670553162738708532447783341639695) := rfl
  have hInt19 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (9257143371609481252603002896005507641670553162738708532447783341639695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (511110837976975914599105471019544182312056703759197123694693367462268735354172186436350372055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1592354603105796246201 : Int) * (1890444392786088345057454743676924933639998527928789335872990770229664 : Int) * (511110837976975914599105471019544182312056703759197123694693367462268735354172186436350372055 : Int) = (3010257830768469691025387311439571686519580499142604626556701647525603050336810153857506464 : Int) * 55212587453759214078649 * 9257143371609481252603002896005507641670553162738708532447783341639695 := rfl
  have hBridge23 : ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH2) = N3.frac (3010257830768469691025387311439571686519580499142604626556701647525603050336810153857506464) (511110837976975914599105471019544182312056703759197123694693367462268735354172186436350372055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (511110837976975914599105471019544182312056703759197123694693367462268735354172186436350372055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 511110837976975914599105471019544182312056703759197123694693367462268735354172186436350372055 + (3010257830768469691025387311439571686519580499142604626556701647525603050336810153857506464 : Int) * 3) * (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 : Int) = (520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447 : Int) * 3 * 511110837976975914599105471019544182312056703759197123694693367462268735354172186436350372055 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH2)) = N3.frac (520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447) (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447 : Int) * 1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 = (520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447 : Int) * 1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH2)) = q11EdgeS003G017082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 1 4 q11EdgeS003G017082E0LogH2 q11EdgeS003G017082E0LogH1 q11EdgeS003G017082E0LogH2_exact hBridge32
theorem q11EdgeS003G017082E0LogH0_exact : hsum (q11EdgeS003G017082E0LogY ^ 2) 0 6 = q11EdgeS003G017082E0LogH0 := by
  have hBridge1 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt2 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge6 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge8 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G017082E0LogH0 = N3.frac (28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644) (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G017082E0LogH1 = N3.frac (520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447) (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165) := rfl
  have hInt19 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1592354603105796246201 : Int) * (520141611469281323672181632953862897371615445256624937574363472404845544505182616897922891447 : Int) * (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) = (276083296429992246279240086184631122905128516588202619675529819866950965323091068714947100064165964550013536380949 : Int) * 55212587453759214078649 * 1533332513930927743797316413058632546936170111277591371084080102386806206062516559309051116165 := rfl
  have hBridge23 : ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH1) = N3.frac (276083296429992246279240086184631122905128516588202619675529819866950965323091068714947100064165964550013536380949) (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 + (276083296429992246279240086184631122905128516588202619675529819866950965323091068714947100064165964550013536380949 : Int) * 1) * (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) = (28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644 : Int) * 1 * 28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH1)) = N3.frac (28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644) (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644 : Int) * 28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 = (28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644 : Int) * 28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G017082E0LogY ^ 2) * q11EdgeS003G017082E0LogH1)) = q11EdgeS003G017082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 0 5 q11EdgeS003G017082E0LogH1 q11EdgeS003G017082E0LogH0 q11EdgeS003G017082E0LogH1_exact hBridge32
theorem q11EdgeS003G017082E0LogP0_exact : (q11EdgeS003G017082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G017082E0LogP0 := by
  have hBridge1 : q11EdgeS003G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G017082E0LogP1_exact : (q11EdgeS003G017082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G017082E0LogP1 := by
  have hBridge1 : q11EdgeS003G017082E0LogP1 = N3.frac (1592354603105796246201) (55212587453759214078649) := rfl
  have hBridge2 : q11EdgeS003G017082E0LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt4 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge8 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge10 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (1592354603105796246201 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 1 * 55212587453759214078649 := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogP0 * (q11EdgeS003G017082E0LogY ^ 2)) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1592354603105796246201 : Int) * 55212587453759214078649 = (1592354603105796246201 : Int) * 55212587453759214078649 := rfl
  have hBridge19 : (q11EdgeS003G017082E0LogP0 * (q11EdgeS003G017082E0LogY ^ 2)) = q11EdgeS003G017082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 0 q11EdgeS003G017082E0LogP0 q11EdgeS003G017082E0LogP1 q11EdgeS003G017082E0LogP0_exact hBridge19
theorem q11EdgeS003G017082E0LogP2_exact : (q11EdgeS003G017082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G017082E0LogP2 := by
  have hBridge1 : q11EdgeS003G017082E0LogP2 = N3.frac (2535593182032217888247760072116222606932401) (3048429813339009374635489871199212849957665201) := rfl
  have hBridge2 : q11EdgeS003G017082E0LogP1 = N3.frac (1592354603105796246201) (55212587453759214078649) := rfl
  have hBridge3 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt4 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge8 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge10 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge9.trans hBridge8
  have hInt11 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3048429813339009374635489871199212849957665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1592354603105796246201 : Int) * (1592354603105796246201 : Int) * (3048429813339009374635489871199212849957665201 : Int) = (2535593182032217888247760072116222606932401 : Int) * 55212587453759214078649 * 55212587453759214078649 := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogP1 * (q11EdgeS003G017082E0LogY ^ 2)) = N3.frac (2535593182032217888247760072116222606932401) (3048429813339009374635489871199212849957665201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3048429813339009374635489871199212849957665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3048429813339009374635489871199212849957665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2535593182032217888247760072116222606932401 : Int) * 3048429813339009374635489871199212849957665201 = (2535593182032217888247760072116222606932401 : Int) * 3048429813339009374635489871199212849957665201 := rfl
  have hBridge19 : (q11EdgeS003G017082E0LogP1 * (q11EdgeS003G017082E0LogY ^ 2)) = q11EdgeS003G017082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 1 q11EdgeS003G017082E0LogP1 q11EdgeS003G017082E0LogP2 q11EdgeS003G017082E0LogP1_exact hBridge19
theorem q11EdgeS003G017082E0LogP3_exact : (q11EdgeS003G017082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G017082E0LogP3 := by
  have hBridge1 : q11EdgeS003G017082E0LogP3 = N3.frac (4037563475012675289202117888493015348197853844200945345560058601) (168311697665626931865509143563736502575828239322521973317232424393449) := rfl
  have hBridge2 : q11EdgeS003G017082E0LogP2 = N3.frac (2535593182032217888247760072116222606932401) (3048429813339009374635489871199212849957665201) := rfl
  have hBridge3 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt4 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge8 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge10 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge9.trans hBridge8
  have hInt11 : (3048429813339009374635489871199212849957665201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (168311697665626931865509143563736502575828239322521973317232424393449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2535593182032217888247760072116222606932401 : Int) * (1592354603105796246201 : Int) * (168311697665626931865509143563736502575828239322521973317232424393449 : Int) = (4037563475012675289202117888493015348197853844200945345560058601 : Int) * 3048429813339009374635489871199212849957665201 * 55212587453759214078649 := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogP2 * (q11EdgeS003G017082E0LogY ^ 2)) = N3.frac (4037563475012675289202117888493015348197853844200945345560058601) (168311697665626931865509143563736502575828239322521973317232424393449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (168311697665626931865509143563736502575828239322521973317232424393449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (168311697665626931865509143563736502575828239322521973317232424393449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4037563475012675289202117888493015348197853844200945345560058601 : Int) * 168311697665626931865509143563736502575828239322521973317232424393449 = (4037563475012675289202117888493015348197853844200945345560058601 : Int) * 168311697665626931865509143563736502575828239322521973317232424393449 := rfl
  have hBridge19 : (q11EdgeS003G017082E0LogP2 * (q11EdgeS003G017082E0LogY ^ 2)) = q11EdgeS003G017082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 2 q11EdgeS003G017082E0LogP2 q11EdgeS003G017082E0LogP3 q11EdgeS003G017082E0LogP2_exact hBridge19
theorem q11EdgeS003G017082E0LogP4_exact : (q11EdgeS003G017082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G017082E0LogP4 := by
  have hBridge1 : q11EdgeS003G017082E0LogP4 = N3.frac (6429232784768268039559954723582589864034133640181432064914882436147907384983383624801) (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401) := rfl
  have hBridge2 : q11EdgeS003G017082E0LogP3 = N3.frac (4037563475012675289202117888493015348197853844200945345560058601) (168311697665626931865509143563736502575828239322521973317232424393449) := rfl
  have hBridge3 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt4 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge8 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge10 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge9.trans hBridge8
  have hInt11 : (168311697665626931865509143563736502575828239322521973317232424393449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4037563475012675289202117888493015348197853844200945345560058601 : Int) * (1592354603105796246201 : Int) * (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 : Int) = (6429232784768268039559954723582589864034133640181432064914882436147907384983383624801 : Int) * 168311697665626931865509143563736502575828239322521973317232424393449 * 55212587453759214078649 := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogP3 * (q11EdgeS003G017082E0LogY ^ 2)) = N3.frac (6429232784768268039559954723582589864034133640181432064914882436147907384983383624801) (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (6429232784768268039559954723582589864034133640181432064914882436147907384983383624801 : Int) * 9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 = (6429232784768268039559954723582589864034133640181432064914882436147907384983383624801 : Int) * 9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 := rfl
  have hBridge19 : (q11EdgeS003G017082E0LogP3 * (q11EdgeS003G017082E0LogY ^ 2)) = q11EdgeS003G017082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 3 q11EdgeS003G017082E0LogP3 q11EdgeS003G017082E0LogP4 q11EdgeS003G017082E0LogP3_exact hBridge19
theorem q11EdgeS003G017082E0LogP5_exact : (q11EdgeS003G017082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G017082E0LogP5 := by
  have hBridge1 : q11EdgeS003G017082E0LogP5 = N3.frac (10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001) (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249) := rfl
  have hBridge2 : q11EdgeS003G017082E0LogP4 = N3.frac (6429232784768268039559954723582589864034133640181432064914882436147907384983383624801) (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401) := rfl
  have hBridge3 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt4 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge8 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge10 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge9.trans hBridge8
  have hInt11 : (9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (6429232784768268039559954723582589864034133640181432064914882436147907384983383624801 : Int) * (1592354603105796246201 : Int) * (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 : Int) = (10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001 : Int) * 9292924326854107538165554018537166951128303704712674976267152135677613370075857935206370401 * 55212587453759214078649 := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogP4 * (q11EdgeS003G017082E0LogY ^ 2)) = N3.frac (10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001) (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001 : Int) * 513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 = (10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001 : Int) * 513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 := rfl
  have hBridge19 : (q11EdgeS003G017082E0LogP4 * (q11EdgeS003G017082E0LogY ^ 2)) = q11EdgeS003G017082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 4 q11EdgeS003G017082E0LogP4 q11EdgeS003G017082E0LogP5 q11EdgeS003G017082E0LogP4_exact hBridge19
theorem q11EdgeS003G017082E0LogP6_exact : (q11EdgeS003G017082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G017082E0LogP6 := by
  have hBridge1 : q11EdgeS003G017082E0LogP6 = N3.frac (16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201) (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601) := rfl
  have hBridge2 : q11EdgeS003G017082E0LogP5 = N3.frac (10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001) (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249) := rfl
  have hBridge3 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hInt4 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge8 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge10 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge9.trans hBridge8
  have hInt11 : (513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10237618419264448595711964526813974198292453429072611421363378983452464629619658665219345453266478405631001 : Int) * (1592354603105796246201 : Int) * (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 : Int) = (16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201 : Int) * 513086397097598887803999606223908440117845179993556022872874523673734813459606951367643119717439098696670639668249 * 55212587453759214078649 := rfl
  have hBridge15 : (q11EdgeS003G017082E0LogP5 * (q11EdgeS003G017082E0LogY ^ 2)) = N3.frac (16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201) (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201 : Int) * 28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 = (16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201 : Int) * 28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 := rfl
  have hBridge19 : (q11EdgeS003G017082E0LogP5 * (q11EdgeS003G017082E0LogY ^ 2)) = q11EdgeS003G017082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0LogY ^ 2) 5 q11EdgeS003G017082E0LogP5 q11EdgeS003G017082E0LogP6 q11EdgeS003G017082E0LogP5_exact hBridge19
def q11EdgeS003G017082E0LogPositive : QI := ⟨((1909268128593 : Rat) / 1099511627776), ((954634064519 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082E0LogPositive_exact : logPos q11EdgeS003G017082E0LogArgument q11EdgeS003G017082E0LogK = q11EdgeS003G017082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G017082E0LogArgument q11EdgeS003G017082E0LogK q11EdgeS003G017082E0LogDown q11EdgeS003G017082E0LogUp q11EdgeS003G017082E0LogY q11EdgeS003G017082E0LogH0 q11EdgeS003G017082E0LogP6 q11EdgeS003G017082E0LogPositive
    q11EdgeS003G017082E0LogDown_exact q11EdgeS003G017082E0LogUp_exact q11EdgeS003G017082E0LogY_exact q11EdgeS003G017082E0LogH0_exact q11EdgeS003G017082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E0LogDown = N3.frac (97534635371) (137438953472) := rfl
  have hBridge5 : q11EdgeS003G017082E0LogUp = N3.frac (780277082969) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082E0LogY = N3.frac (-39904318101) (234973588843) := rfl
  have hBridge7 : q11EdgeS003G017082E0LogH0 = N3.frac (28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644) (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695) := rfl
  have hBridge8 : q11EdgeS003G017082E0LogP6 = N3.frac (16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201) (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (97534635371 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 97534635370 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G017082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (234973588843 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 234973588842 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-39904318101 : Int) * 1 < (0 : Int) * 234973588843 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 39904318100 rfl
  have hBridge16 : q11EdgeS003G017082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G017082E0LogY) = N3.frac (39904318101) (234973588843) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-39904318101) (234973588843))
  have hInt18 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-39904318101 : Int) * (28495835136797931075499218428499595329386613416233783877683628621922365705601473393935318684523316392866898718134644 : Int) * (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 : Int) = (-1137106869852437492195393859547729176173617294972507229237972791569138343242774511845883041006027282892428613801793971524391044 : Int) * 234973588843 * 28219751840367938829219978342314964206481484899645581258008098802055414740278382325220371584459150428316885181753695 := rfl
  have hBridge22 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0) = N3.frac (-1137106869852437492195393859547729176173617294972507229237972791569138343242774511845883041006027282892428613801793971524391044) (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1137106869852437492195393859547729176173617294972507229237972791569138343242774511845883041006027282892428613801793971524391044 : Int) * (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 : Int) = (-2274213739704874984390787719095458352347234589945014458475945583138276686485549023691766082012054565784857227603587943048782088 : Int) * 1 * 6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) = N3.frac (-2274213739704874984390787719095458352347234589945014458475945583138276686485549023691766082012054565784857227603587943048782088) (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (6656526282092464635248453698557506857393819425756783673832235320354876005738665801528510321743726121152477540944440962305685666469545273205865839643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39904318101 : Int) * (16301918814756430194435226821403400451334412638356716814820841748974557478688159667786346422291127182048475850909990326554077201 : Int) * (6656526282092464635248453698557506857393819425756783673832235320354876005738665801528510321743726121152477540944440962305685666469545273205865839643 : Int) = (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301 : Int) * 234973588843 * 28328827571085406385433651869149388533407784078668542506635486143494396428814329600474205077653115807598345543155410596299336135554115601 := rfl
  have hBridge32 : ((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) = N3.frac (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301) (6656526282092464635248453698557506857393819425756783673832235320354876005738665801528510321743726121152477540944440962305685666469545273205865839643) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (234973588843 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-39904318101 : Int) * (-39904318101 : Int) * (55212587453759214078649 : Int) = (1592354603105796246201 : Int) * 234973588843 * 234973588843 := rfl
  have hBridge37 : (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) = N3.frac (1592354603105796246201) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G017082E0LogY ^ 2) = (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogY) := pow_two q11EdgeS003G017082E0LogY
  have hBridge39 : (q11EdgeS003G017082E0LogY ^ 2) = N3.frac (1592354603105796246201) (55212587453759214078649) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 55212587453759214078649 - (1592354603105796246201 : Int) * 1) * (55212587453759214078649 : Int) = (53620232850653417832448 : Int) * 1 * 55212587453759214078649 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2)) = N3.frac (53620232850653417832448) (55212587453759214078649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (6656526282092464635248453698557506857393819425756783673832235320354876005738665801528510321743726121152477540944440962305685666469545273205865839643 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (55212587453759214078649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (6464549221157549780851567722031855044782514878761922060309142251362481826245856492942377908065871324851563720866870616852287889975913013847403790336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (53620232850653417832448 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301 : Int) * 55212587453759214078649 * (6464549221157549780851567722031855044782514878761922060309142251362481826245856492942377908065871324851563720866870616852287889975913013847403790336 : Int) = (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301 : Int) * 6656526282092464635248453698557506857393819425756783673832235320354876005738665801528510321743726121152477540944440962305685666469545273205865839643 * (53620232850653417832448 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))) = N3.frac (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301) (6464549221157549780851567722031855044782514878761922060309142251362481826245856492942377908065871324851563720866870616852287889975913013847403790336) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (6464549221157549780851567722031855044782514878761922060309142251362481826245856492942377908065871324851563720866870616852287889975913013847403790336 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301 : Int) * (3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 : Int) = (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301 : Int) * 1 * 6464549221157549780851567722031855044782514878761922060309142251362481826245856492942377908065871324851563720866870616852287889975913013847403790336 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2)))) = N3.frac (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301) (3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge61 : (q11EdgeS003G017082E0LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS003G017082E0LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G017082E0LogK : Rat) = N3.frac (3) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (3 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G017082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((780277082969 : Int) * 137438953472 - (97534635371 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge71 : (q11EdgeS003G017082E0LogUp - q11EdgeS003G017082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (780277082968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (97534635371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 137438953472 * (780277082968 : Int) = (1 : Int) * 1099511627776 * (97534635371 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G017082E0LogUp - q11EdgeS003G017082E0LogDown) / q11EdgeS003G017082E0LogDown) = N3.frac (1) (780277082968) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-2274213739704874984390787719095458352347234589945014458475945583138276686485549023691766082012054565784857227603587943048782088 : Int) * 3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 - (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301 : Int) * 6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885) * (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) = (-60971935173343781849987247772436108699438619908031311171146810460254652196942905740384518357686606115914387719173094561276148484332508439730488137267 : Int) * 6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 * 3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) = N3.frac (-60971935173343781849987247772436108699438619908031311171146810460254652196942905740384518357686606115914387719173094561276148484332508439730488137267) (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G017082E0LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-60971935173343781849987247772436108699438619908031311171146810460254652196942905740384518357686606115914387719173094561276148484332508439730488137267 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240) * (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 : Int) = (29440021542659259940684891060035891228405182165954105537427525667097238219821591687182271716463306759047254005937647876024807115759818757595079419082653218484018749 : Int) * 177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) + ((q11EdgeS003G017082E0LogK : Rat) * L2.lo)) = N3.frac (29440021542659259940684891060035891228405182165954105537427525667097238219821591687182271716463306759047254005937647876024807115759818757595079419082653218484018749) (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-2274213739704874984390787719095458352347234589945014458475945583138276686485549023691766082012054565784857227603587943048782088 : Int) * 3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 + (650516954040717483313944571121368406853135371848981101688586380475661932185280851565624850139688416302310117156928904309646763807215715301 : Int) * 6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885) * (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) = (-60971935101786916905508324607902205876088095154186420267758889274510150344620093200003624685467872600548661925918981674013969010271364420936759454157 : Int) * 6630896366190108628296509985408481108260042188501433926940941709078289866484014239847489902054384861272419123211832054626024885 * 3232274610578774890425783861015927522391257439380961030154571125681240913122928246471188954032935662425781860433435308426143944987956506923701895168 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) = N3.frac (-60971935101786916905508324607902205876088095154186420267758889274510150344620093200003624685467872600548661925918981674013969010271364420936759454157) (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (780277082968 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-60971935101786916905508324607902205876088095154186420267758889274510150344620093200003624685467872600548661925918981674013969010271364420936759454157 : Int) * 780277082968 + (1 : Int) * 177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240) * (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) = (-60971935101559081041220710554484438431461960245698334534453337866787620760908624389762368304132326447292551316378481377365970505032458321804302166477 : Int) * 177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 * 780277082968 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) + ((q11EdgeS003G017082E0LogUp - q11EdgeS003G017082E0LogDown) / q11EdgeS003G017082E0LogDown)) = N3.frac (-60971935101559081041220710554484438431461960245698334534453337866787620760908624389762368304132326447292551316378481377365970505032458321804302166477) (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G017082E0LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-60971935101559081041220710554484438431461960245698334534453337866787620760908624389762368304132326447292551316378481377365970505032458321804302166477 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240) * (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 : Int) = (29440021549505182487958513814008628361898311323916962276270301972387926735104202159514229991707024222472850489188270393439895005075573356576602906337083304967250371 : Int) * 177775103581832618973418112355876013731519159165952856658501411912468250221761053555915392471811461433418002323838941963437916974337607880803604234240 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) + ((q11EdgeS003G017082E0LogUp - q11EdgeS003G017082E0LogDown) / q11EdgeS003G017082E0LogDown)) + ((q11EdgeS003G017082E0LogK : Rat) * L2.hi)) = N3.frac (29440021549505182487958513814008628361898311323916962276270301972387926735104202159514229991707024222472850489188270393439895005075573356576602906337083304967250371) (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1909268128593 : Int) * 16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 ≤ (29440021542659259940684891060035891228405182165954105537427525667097238219821591687182271716463306759047254005937647876024807115759818757595079419082653218484018749 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9033785633849969283961106561746226900123325271714480099154138984904684599852998146989625767874298523516146325158064190885642547458396601856484940288825755093172224 rfl
  have hInt115 : (29440021542659259940684891060035891228405182165954105537427525667097238219821591687182271716463306759047254005937647876024807115759818757595079419082653218484018749 : Int) * 1099511627776 < ((1909268128593 : Int)+1) * 16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7920169404395481591647157632349004511955451961977007848166933775912676299286506624807114999777398771998723586401893500634849717702889550106139059711174244906827775 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) + ((q11EdgeS003G017082E0LogK : Rat) * L2.lo))) = N3.frac (1909268128593) 1099511627776 := root129_rdn_cert (1909268128593 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1909268129038 : Int)-1) * 16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 < (29440021549505182487958513814008628361898311323916962276270301972387926735104202159514229991707024222472850489188270393439895005075573356576602906337083304967250371 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8649192234111045603007980756654129320695078584805733457805883476168138482168533308169956259036033677546989480919042199456534783780346349945842396655281789149904895 rfl
  have hInt119 : (29440021549505182487958513814008628361898311323916962276270301972387926735104202159514229991707024222472850489188270393439895005075573356576602906337083304967250371 : Int) * 1099511627776 ≤ (1909268129038 : Int) * 16953955038245450875608264194095231412078777233691487947321072760817360899139504771796740767651697295514869911559957691520492265161286151962624000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8304762804134405272600283437441102091383698648885754489515189284649222416970971463626784508615663617967880430640915492063957481380939802016781603344718210850095104 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) + ((q11EdgeS003G017082E0LogUp - q11EdgeS003G017082E0LogDown) / q11EdgeS003G017082E0LogDown)) + ((q11EdgeS003G017082E0LogK : Rat) * L2.hi))) = N3.frac (1909268129038) 1099511627776 := root129_rup_cert (1909268129038 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G017082E0LogPositive.lo = N3.frac (1909268128593) (1099511627776) := rfl
  have hBridge122 : q11EdgeS003G017082E0LogPositive.hi = N3.frac (954634064519) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1909268128593 : Int) * 1099511627776 = (1909268128593 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) + ((q11EdgeS003G017082E0LogK : Rat) * L2.lo))) = q11EdgeS003G017082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1909268129038 : Int) * 549755813888 = (954634064519 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G017082E0LogY * q11EdgeS003G017082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS003G017082E0LogY) * q11EdgeS003G017082E0LogP6) / ((1 : Rat) - (q11EdgeS003G017082E0LogY ^ 2))))) + ((q11EdgeS003G017082E0LogUp - q11EdgeS003G017082E0LogDown) / q11EdgeS003G017082E0LogDown)) + ((q11EdgeS003G017082E0LogK : Rat) * L2.hi))) = q11EdgeS003G017082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G017082E0LogValue : QI := ⟨((1909268128593 : Rat) / 1099511627776), ((954634064519 : Rat) / 549755813888)⟩
theorem q11EdgeS003G017082E0LogValue_exact : logI q11EdgeS003G017082E0LogArgument = q11EdgeS003G017082E0LogValue := by
  refine q11LogI082_exact q11EdgeS003G017082E0LogArgument q11EdgeS003G017082E0LogK q11EdgeS003G017082E0LogPositive q11EdgeS003G017082E0LogValue q11EdgeS003G017082E0LogK_exact q11EdgeS003G017082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E0LogArgument = N3.frac (146621438573492675336639834515694767367978881) (25826078343134631049929012346377372025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (25826078343134631049929012346377372025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25826078343134631049929012346377372024999999 rfl
  have hInt7 : (0 : Int) * 25826078343134631049929012346377372025000000 < (146621438573492675336639834515694767367978881 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 146621438573492675336639834515694767367978880 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G017082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082E0LogPositive.lo = N3.frac (1909268128593) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G017082E0LogPositive.hi = N3.frac (954634064519) (549755813888) := rfl
  have hBridge11 : q11EdgeS003G017082E0LogValue.lo = N3.frac (1909268128593) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G017082E0LogValue.hi = N3.frac (954634064519) (549755813888) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1909268128593 : Int) * 1099511627776 = (1909268128593 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G017082E0LogPositive.lo = q11EdgeS003G017082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (954634064519 : Int) * 549755813888 = (954634064519 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS003G017082E0LogPositive.hi = q11EdgeS003G017082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G017082E0AtanMagnitude : Rat := ((12019693141348611356609 : Rat) / 1465747372950000000000)
def q11EdgeS003G017082E0AtanReduced : Rat := ((1465747372950000000000 : Rat) / 12019693141348611356609)
def q11EdgeS003G017082E0AtanRatio : Rat := ((1465747372950000000000 : Rat) / 12019693141348611356609)
def q11EdgeS003G017082E0AtanDown : Rat := ((33520121125 : Rat) / 274877906944)
def q11EdgeS003G017082E0AtanUp : Rat := ((134080484501 : Rat) / 1099511627776)
def q11EdgeS003G017082E0AtanIndex : Nat := 0
theorem q11EdgeS003G017082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G017082E0AtanArgument = q11EdgeS003G017082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS003G017082E0AtanArgument = N3.frac (12019693141348611356609) (1465747372950000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (0 : Int) * 1465747372950000000000 ≤ (12019693141348611356609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12019693141348611356609 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G017082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G017082E0AtanMagnitude = N3.frac (12019693141348611356609) (1465747372950000000000) := rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12019693141348611356609 : Int) * 1465747372950000000000 = (12019693141348611356609 : Int) * 1465747372950000000000 := rfl
  have hBridge11 : q11EdgeS003G017082E0AtanArgument = q11EdgeS003G017082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G017082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS003G017082E0AtanMagnitude = q11EdgeS003G017082E0AtanReduced := by
  have hBridge1 : q11EdgeS003G017082E0AtanMagnitude = N3.frac (12019693141348611356609) (1465747372950000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt5 : (1 : Int) * 1465747372950000000000 < (12019693141348611356609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10553945768398611356608 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1465747372950000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 1465747372950000000000 * (12019693141348611356609 : Int) = (1465747372950000000000 : Int) * 1 * (12019693141348611356609 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G017082E0AtanMagnitude) = N3.frac (1465747372950000000000) (12019693141348611356609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G017082E0AtanReduced = N3.frac (1465747372950000000000) (12019693141348611356609) := rfl
  have hInt14 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1465747372950000000000 : Int) * 12019693141348611356609 = (1465747372950000000000 : Int) * 12019693141348611356609 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G017082E0AtanMagnitude) = q11EdgeS003G017082E0AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G017082E0AtanIndex_exact : atIdx q11EdgeS003G017082E0AtanReduced = q11EdgeS003G017082E0AtanIndex := by
  have hBridge1 : q11EdgeS003G017082E0AtanReduced = N3.frac (1465747372950000000000) (12019693141348611356609) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (12019693141348611356609 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12019693141348611356608 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (1465747372950000000000 : Int) * 8 < (1 : Int) * 12019693141348611356609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 293714157748611356608 rfl
  have hBridge13 : q11EdgeS003G017082E0AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS003G017082E0AtanIndex]
theorem q11EdgeS003G017082E0AtanRatio_exact : (q11EdgeS003G017082E0AtanReduced - (q11EdgeS003G017082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS003G017082E0AtanReduced * ((q11EdgeS003G017082E0AtanIndex : Rat) / 4)) = q11EdgeS003G017082E0AtanRatio := by
  have hBridge1 : q11EdgeS003G017082E0AtanReduced = N3.frac (1465747372950000000000) (12019693141348611356609) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS003G017082E0AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS003G017082E0AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS003G017082E0AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((1465747372950000000000 : Int) * 1 - (0 : Int) * 12019693141348611356609) * (12019693141348611356609 : Int) = (1465747372950000000000 : Int) * 12019693141348611356609 * 1 := rfl
  have hBridge16 : (q11EdgeS003G017082E0AtanReduced - ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (1465747372950000000000) (12019693141348611356609) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1465747372950000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 12019693141348611356609 * 1 := rfl
  have hBridge22 : (q11EdgeS003G017082E0AtanReduced * ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G017082E0AtanReduced * ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1465747372950000000000 : Int) * 1 * (12019693141348611356609 : Int) = (1465747372950000000000 : Int) * 12019693141348611356609 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082E0AtanReduced - ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082E0AtanReduced * ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1465747372950000000000) (12019693141348611356609) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G017082E0AtanRatio = N3.frac (1465747372950000000000) (12019693141348611356609) := rfl
  have hInt35 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (12019693141348611356609 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (1465747372950000000000 : Int) * 12019693141348611356609 = (1465747372950000000000 : Int) * 12019693141348611356609 := rfl
  have hBridge38 : ((q11EdgeS003G017082E0AtanReduced - ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G017082E0AtanReduced * ((q11EdgeS003G017082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G017082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G017082E0AtanDown_exact : rdn q11EdgeS003G017082E0AtanRatio = q11EdgeS003G017082E0AtanDown := by
  have hBridge1 : q11EdgeS003G017082E0AtanRatio = N3.frac (1465747372950000000000) (12019693141348611356609) := rfl
  have hInt2 : 0 < (12019693141348611356609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (134080484500 : Int) * 12019693141348611356609 ≤ (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7301456962863002939500 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 < ((134080484500 : Int)+1) * 12019693141348611356609 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4718236178485608417108 rfl
  have hBridge5 : (rdn q11EdgeS003G017082E0AtanRatio) = N3.frac (134080484500) 1099511627776 := root129_rdn_cert (134080484500 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134080484500 : Int) * 274877906944 = (33520121125 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G017082E0AtanRatio) = q11EdgeS003G017082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G017082E0AtanUp_exact : rup q11EdgeS003G017082E0AtanRatio = q11EdgeS003G017082E0AtanUp := by
  have hBridge1 : q11EdgeS003G017082E0AtanRatio = N3.frac (1465747372950000000000) (12019693141348611356609) := rfl
  have hInt2 : 0 < (12019693141348611356609 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((134080484501 : Int)-1) * 12019693141348611356609 < (1465747372950000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7301456962863002939499 rfl
  have hInt4 : (1465747372950000000000 : Int) * 1099511627776 ≤ (134080484501 : Int) * 12019693141348611356609 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4718236178485608417109 rfl
  have hBridge5 : (rup q11EdgeS003G017082E0AtanRatio) = N3.frac (134080484501) 1099511627776 := root129_rup_cert (134080484501 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G017082E0AtanUp = N3.frac (134080484501) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (134080484501 : Int) * 1099511627776 = (134080484501 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G017082E0AtanRatio) = q11EdgeS003G017082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G017082E0AtanH0 : Rat := ((1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593 : Rat) / (693 * 2 ^ 380))
def q11EdgeS003G017082E0AtanH1 : Rat := ((7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071 : Rat) / (693 * 2 ^ 304))
def q11EdgeS003G017082E0AtanH2 : Rat := ((295792933167632271981090655756141260630858318998802420880119859793385133 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS003G017082E0AtanH3 : Rat := ((558732575952205714627339444327966481354158022479 : Rat) / (693 * 2 ^ 152))
def q11EdgeS003G017082E0AtanH4 : Rat := ((821024114302945516219871 : Rat) / (99 * 2 ^ 76))
def q11EdgeS003G017082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G017082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G017082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G017082E0AtanP1 : Rat := ((1123598520234671265625 : Rat) / (1 * 2 ^ 76))
def q11EdgeS003G017082E0AtanP2 : Rat := ((1262473634673542973540624352910039306640625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS003G017082E0AtanP3 : Rat := ((1418513507754479853893678896109282062333327997732852935791015625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS003G017082E0AtanP4 : Rat := ((1593839678245826447375655884100417794237593194805069135878655914630949497222900390625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS003G017082E0AtanP5 : Rat := ((1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS003G017082E0AtanP6 : Rat := ((2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS003G017082E0AtanH6_exact : hsum (-q11EdgeS003G017082E0AtanDown ^ 2) 6 0 = q11EdgeS003G017082E0AtanH6 := by
  have hBridge1 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge8 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (-1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G017082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G017082E0AtanH5_exact : hsum (-q11EdgeS003G017082E0AtanDown ^ 2) 5 1 = q11EdgeS003G017082E0AtanH5 := by
  have hBridge1 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge8 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (-1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E0AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1123598520234671265625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH6)) = q11EdgeS003G017082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E0AtanDown ^ 2) 5 0 q11EdgeS003G017082E0AtanH6 q11EdgeS003G017082E0AtanH5 q11EdgeS003G017082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_bcf8686c1ccedde7 : q11EdgeS003G017082E0AtanH4 = N3.frac (821024114302945516219871) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanH4_exact : hsum (-q11EdgeS003G017082E0AtanDown ^ 2) 4 2 = q11EdgeS003G017082E0AtanH4 := by
  have hBridge1 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge8 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (-1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E0AtanH4 = N3.frac (821024114302945516219871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bcf8686c1ccedde7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E0AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1123598520234671265625 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-1123598520234671265625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH5) = N3.frac (-1123598520234671265625) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-1123598520234671265625 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (821024114302945516219871 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH5)) = N3.frac (821024114302945516219871) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (821024114302945516219871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (821024114302945516219871 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH5)) = q11EdgeS003G017082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E0AtanDown ^ 2) 4 1 q11EdgeS003G017082E0AtanH5 q11EdgeS003G017082E0AtanH4 q11EdgeS003G017082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f1ebd2b06b4d0945 : q11EdgeS003G017082E0AtanH3 = N3.frac (558732575952205714627339444327966481354158022479) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanH3_exact : hsum (-q11EdgeS003G017082E0AtanDown ^ 2) 3 3 = q11EdgeS003G017082E0AtanH3 := by
  have hBridge1 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge8 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (-1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E0AtanH3 = N3.frac (558732575952205714627339444327966481354158022479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f1ebd2b06b4d0945
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E0AtanH4 = N3.frac (821024114302945516219871) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_bcf8686c1ccedde7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1123598520234671265625 : Int) * (821024114302945516219871 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-922501479907771181677399939147656093344234375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH4) = N3.frac (-922501479907771181677399939147656093344234375) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-922501479907771181677399939147656093344234375 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (558732575952205714627339444327966481354158022479 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH4)) = N3.frac (558732575952205714627339444327966481354158022479) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (558732575952205714627339444327966481354158022479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (558732575952205714627339444327966481354158022479 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH4)) = q11EdgeS003G017082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E0AtanDown ^ 2) 3 2 q11EdgeS003G017082E0AtanH4 q11EdgeS003G017082E0AtanH3 q11EdgeS003G017082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a5898885e10be8a1 : q11EdgeS003G017082E0AtanH2 = N3.frac (295792933167632271981090655756141260630858318998802420880119859793385133) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanH2_exact : hsum (-q11EdgeS003G017082E0AtanDown ^ 2) 2 4 = q11EdgeS003G017082E0AtanH2 := by
  have hBridge1 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge8 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (-1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E0AtanH2 = N3.frac (295792933167632271981090655756141260630858318998802420880119859793385133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5898885e10be8a1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E0AtanH3 = N3.frac (558732575952205714627339444327966481354158022479) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_f1ebd2b06b4d0945
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1123598520234671265625 : Int) * (558732575952205714627339444327966481354158022479 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-627791095546804412435441505746480855686067671665489358071394129984375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH3) = N3.frac (-627791095546804412435441505746480855686067671665489358071394129984375) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-627791095546804412435441505746480855686067671665489358071394129984375 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (295792933167632271981090655756141260630858318998802420880119859793385133 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH3)) = N3.frac (295792933167632271981090655756141260630858318998802420880119859793385133) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (295792933167632271981090655756141260630858318998802420880119859793385133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (295792933167632271981090655756141260630858318998802420880119859793385133 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH3)) = q11EdgeS003G017082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E0AtanDown ^ 2) 2 3 q11EdgeS003G017082E0AtanH3 q11EdgeS003G017082E0AtanH2 q11EdgeS003G017082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4adef5ef977b75b7 : q11EdgeS003G017082E0AtanH1 = N3.frac (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071) (((693 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanH1_exact : hsum (-q11EdgeS003G017082E0AtanDown ^ 2) 1 5 = q11EdgeS003G017082E0AtanH1 := by
  have hBridge1 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge8 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (-1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E0AtanH1 = N3.frac (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4adef5ef977b75b7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E0AtanH2 = N3.frac (295792933167632271981090655756141260630858318998802420880119859793385133) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_a5898885e10be8a1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1123598520234671265625 : Int) * (295792933167632271981090655756141260630858318998802420880119859793385133 : Int) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (-66470500400604926938314046868765314321984306911053757904565743770741339025642880032833790625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH2) = N3.frac (-66470500400604926938314046868765314321984306911053757904565743770741339025642880032833790625) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 304 : Nat) : Int) + (-66470500400604926938314046868765314321984306911053757904565743770741339025642880032833790625 : Int) * 3) * (((693 * 2 ^ 304 : Nat) : Int) : Int) = (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071 : Int) * 3 * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH2)) = N3.frac (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071) (((693 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) = (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071 : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH2)) = q11EdgeS003G017082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E0AtanDown ^ 2) 1 4 q11EdgeS003G017082E0AtanH2 q11EdgeS003G017082E0AtanH1 q11EdgeS003G017082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_4993cf87e0a83d41 : q11EdgeS003G017082E0AtanH0 = N3.frac (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593) (((693 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanH0_exact : hsum (-q11EdgeS003G017082E0AtanDown ^ 2) 0 6 = q11EdgeS003G017082E0AtanH0 := by
  have hBridge1 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge8 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (-1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G017082E0AtanH0 = N3.frac (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4993cf87e0a83d41
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G017082E0AtanH1 = N3.frac (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071) (((693 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_4adef5ef977b75b7
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1123598520234671265625 : Int) * (7462414468131655647909861217492296368924242876078246624446609357043051944899649586021002911071 : Int) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (-8384757853770529698995928017401428829351673865265105306897378264481494624629628330894030091765623275892840894234375 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH1) = N3.frac (-8384757853770529698995928017401428829351673865265105306897378264481494624629628330894030091765623275892840894234375) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 380 : Nat) : Int) + (-8384757853770529698995928017401428829351673865265105306897378264481494624629628330894030091765623275892840894234375 : Int) * 1) * (((693 * 2 ^ 380 : Nat) : Int) : Int) = (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593 : Int) * 1 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH1)) = N3.frac (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593) (((693 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) = (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593 : Int) * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G017082E0AtanDown ^ 2)) * q11EdgeS003G017082E0AtanH1)) = q11EdgeS003G017082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G017082E0AtanDown ^ 2) 0 5 q11EdgeS003G017082E0AtanH1 q11EdgeS003G017082E0AtanH0 q11EdgeS003G017082E0AtanH1_exact hBridge33
theorem q11EdgeS003G017082E0AtanP0_exact : (q11EdgeS003G017082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G017082E0AtanP0 := by
  have hBridge1 : q11EdgeS003G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G017082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_87f13b3ffc9b5fb7 : q11EdgeS003G017082E0AtanP1 = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanP1_exact : (q11EdgeS003G017082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G017082E0AtanP1 := by
  have hBridge1 : q11EdgeS003G017082E0AtanP1 = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_87f13b3ffc9b5fb7
  have hBridge2 : q11EdgeS003G017082E0AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge10 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1123598520234671265625 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0AtanP0 * (q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1123598520234671265625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (1123598520234671265625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E0AtanP0 * (q11EdgeS003G017082E0AtanDown ^ 2)) = q11EdgeS003G017082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0AtanDown ^ 2) 0 q11EdgeS003G017082E0AtanP0 q11EdgeS003G017082E0AtanP1 q11EdgeS003G017082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_4bfa7989e31250ed : q11EdgeS003G017082E0AtanP2 = N3.frac (1262473634673542973540624352910039306640625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanP2_exact : (q11EdgeS003G017082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G017082E0AtanP2 := by
  have hBridge1 : q11EdgeS003G017082E0AtanP2 = N3.frac (1262473634673542973540624352910039306640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4bfa7989e31250ed
  have hBridge2 : q11EdgeS003G017082E0AtanP1 = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_87f13b3ffc9b5fb7
  have hBridge3 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge10 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1123598520234671265625 : Int) * (1123598520234671265625 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (1262473634673542973540624352910039306640625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0AtanP1 * (q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (1262473634673542973540624352910039306640625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1262473634673542973540624352910039306640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (1262473634673542973540624352910039306640625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E0AtanP1 * (q11EdgeS003G017082E0AtanDown ^ 2)) = q11EdgeS003G017082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0AtanDown ^ 2) 1 q11EdgeS003G017082E0AtanP1 q11EdgeS003G017082E0AtanP2 q11EdgeS003G017082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_7f027f118d1dc529 : q11EdgeS003G017082E0AtanP3 = N3.frac (1418513507754479853893678896109282062333327997732852935791015625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanP3_exact : (q11EdgeS003G017082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G017082E0AtanP3 := by
  have hBridge1 : q11EdgeS003G017082E0AtanP3 = N3.frac (1418513507754479853893678896109282062333327997732852935791015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f027f118d1dc529
  have hBridge2 : q11EdgeS003G017082E0AtanP2 = N3.frac (1262473634673542973540624352910039306640625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_4bfa7989e31250ed
  have hBridge3 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge10 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1262473634673542973540624352910039306640625 : Int) * (1123598520234671265625 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (1418513507754479853893678896109282062333327997732852935791015625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0AtanP2 * (q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (1418513507754479853893678896109282062333327997732852935791015625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1418513507754479853893678896109282062333327997732852935791015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (1418513507754479853893678896109282062333327997732852935791015625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E0AtanP2 * (q11EdgeS003G017082E0AtanDown ^ 2)) = q11EdgeS003G017082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0AtanDown ^ 2) 2 q11EdgeS003G017082E0AtanP2 q11EdgeS003G017082E0AtanP3 q11EdgeS003G017082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7db6115446275cc5 : q11EdgeS003G017082E0AtanP4 = N3.frac (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanP4_exact : (q11EdgeS003G017082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G017082E0AtanP4 := by
  have hBridge1 : q11EdgeS003G017082E0AtanP4 = N3.frac (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7db6115446275cc5
  have hBridge2 : q11EdgeS003G017082E0AtanP3 = N3.frac (1418513507754479853893678896109282062333327997732852935791015625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_7f027f118d1dc529
  have hBridge3 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge10 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1418513507754479853893678896109282062333327997732852935791015625 : Int) * (1123598520234671265625 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0AtanP3 * (q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E0AtanP3 * (q11EdgeS003G017082E0AtanDown ^ 2)) = q11EdgeS003G017082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0AtanDown ^ 2) 3 q11EdgeS003G017082E0AtanP3 q11EdgeS003G017082E0AtanP4 q11EdgeS003G017082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ea6f727b84c3af6d : q11EdgeS003G017082E0AtanP5 = N3.frac (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanP5_exact : (q11EdgeS003G017082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G017082E0AtanP5 := by
  have hBridge1 : q11EdgeS003G017082E0AtanP5 = N3.frac (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea6f727b84c3af6d
  have hBridge2 : q11EdgeS003G017082E0AtanP4 = N3.frac (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7db6115446275cc5
  have hBridge3 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge10 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1593839678245826447375655884100417794237593194805069135878655914630949497222900390625 : Int) * (1123598520234671265625 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0AtanP4 * (q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E0AtanP4 * (q11EdgeS003G017082E0AtanDown ^ 2)) = q11EdgeS003G017082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0AtanDown ^ 2) 4 q11EdgeS003G017082E0AtanP4 q11EdgeS003G017082E0AtanP5 q11EdgeS003G017082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_df292ac5662f4cbc : q11EdgeS003G017082E0AtanP6 = N3.frac (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanP6_exact : (q11EdgeS003G017082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G017082E0AtanP6 := by
  have hBridge1 : q11EdgeS003G017082E0AtanP6 = N3.frac (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_df292ac5662f4cbc
  have hBridge2 : q11EdgeS003G017082E0AtanP5 = N3.frac (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_ea6f727b84c3af6d
  have hBridge3 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33520121125 : Int) * (33520121125 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (1123598520234671265625 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G017082E0AtanDown ^ 2) = (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanDown) := pow_two q11EdgeS003G017082E0AtanDown
  have hBridge10 : (q11EdgeS003G017082E0AtanDown ^ 2) = N3.frac (1123598520234671265625) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1790835903968315166945435707684263591123347600410054196549729434550850481184731862322427332401275634765625 : Int) * (1123598520234671265625 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G017082E0AtanP5 * (q11EdgeS003G017082E0AtanDown ^ 2)) = N3.frac (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G017082E0AtanP5 * (q11EdgeS003G017082E0AtanDown ^ 2)) = q11EdgeS003G017082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G017082E0AtanDown ^ 2) 5 q11EdgeS003G017082E0AtanP5 q11EdgeS003G017082E0AtanP6 q11EdgeS003G017082E0AtanP5_exact hBridge19
def q11EdgeS003G017082E0AtanSeries : QI := ⟨((55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Rat) / (9009 * 2 ^ 494)), ((55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G017082E0AtanShifted : QI := ⟨((55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Rat) / (9009 * 2 ^ 494)), ((55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Rat) / (9009 * 2 ^ 494))⟩
def q11EdgeS003G017082E0AtanPositive : QI := ⟨((63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063 : Rat) / (859165191650390625 * 2 ^ 494)), ((63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS003G017082E0AtanValue : QI := ⟨((1593687097563 : Rat) / 1099511627776), ((1593687097565 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_0e7191877d580901 : q11EdgeS003G017082E0AtanSeries.lo = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_25a7ece506491fee : q11EdgeS003G017082E0AtanSeries.hi = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanSeries_exact : atser q11EdgeS003G017082E0AtanRatio = q11EdgeS003G017082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G017082E0AtanRatio q11EdgeS003G017082E0AtanDown q11EdgeS003G017082E0AtanUp q11EdgeS003G017082E0AtanH0 q11EdgeS003G017082E0AtanP6 q11EdgeS003G017082E0AtanSeries
    q11EdgeS003G017082E0AtanDown_exact q11EdgeS003G017082E0AtanUp_exact q11EdgeS003G017082E0AtanH0_exact q11EdgeS003G017082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E0AtanDown = N3.frac (33520121125) (274877906944) := rfl
  have hBridge5 : q11EdgeS003G017082E0AtanUp = N3.frac (134080484501) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G017082E0AtanH0 = N3.frac (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593) (((693 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_4993cf87e0a83d41
  have hBridge7 : q11EdgeS003G017082E0AtanP6 = N3.frac (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_df292ac5662f4cbc
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (33520121125 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33520121125 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS003G017082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (33520121125 : Int) * (1698214635527565351182839996320068844103164533286769553498613079806911329603343306275986377072937285416544233935929593 : Int) * (((693 * 2 ^ 418 : Nat) : Int) : Int) = (56924360279131718848001958698143261922676817151576609793235677954636959380438865831329036038334780766691258800452695446831952125 : Int) * 274877906944 * ((693 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanH0) = N3.frac (56924360279131718848001958698143261922676817151576609793235677954636959380438865831329036038334780766691258800452695446831952125) (((693 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33520121125 : Int) * (2012180571681918776584379962035159761115412176091311785238099286340939980057816252942084389051088623251416720449924468994140625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (67448536488149662363520230110441456701314681246880600101321075042924366177893085301612306330964114464496979797331732697784900665283203125 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanP6) = N3.frac (67448536488149662363520230110441456701314681246880600101321075042924366177893085301612306330964114464496979797331732697784900665283203125) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (67448536488149662363520230110441456701314681246880600101321075042924366177893085301612306330964114464496979797331732697784900665283203125 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (67448536488149662363520230110441456701314681246880600101321075042924366177893085301612306330964114464496979797331732697784900665283203125 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanP6) / (13 : Rat)) = N3.frac (67448536488149662363520230110441456701314681246880600101321075042924366177893085301612306330964114464496979797331732697784900665283203125) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : ((56924360279131718848001958698143261922676817151576609793235677954636959380438865831329036038334780766691258800452695446831952125 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (67448536488149662363520230110441456701314681246880600101321075042924366177893085301612306330964114464496979797331732697784900665283203125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanH0) - ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanP6) / (13 : Rat))) = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((693 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt37 : ((56924360279131718848001958698143261922676817151576609793235677954636959380438865831329036038334780766691258800452695446831952125 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (67448536488149662363520230110441456701314681246880600101321075042924366177893085301612306330964114464496979797331732697784900665283203125 : Int) * ((693 * 2 ^ 418 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (55914079736568042282729873372877329930380137851203121286866679803137544030244936272545944692216084917422544971376540510673565831826200056245906250997625 : Int) * ((693 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanH0) + ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanP6) / (13 : Rat))) = N3.frac (55914079736568042282729873372877329930380137851203121286866679803137544030244936272545944692216084917422544971376540510673565831826200056245906250997625) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((134080484501 : Int) * 274877906944 - (33520121125 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS003G017082E0AtanUp - q11EdgeS003G017082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt47 : ((55914079736568042282729873372877329930380137851203121286866679803137544030244936272545944692216084917422544971376540510673565831826200056245906250997625 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 494 : Nat) : Int)) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanH0) + ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G017082E0AtanUp - q11EdgeS003G017082E0AtanDown)) = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS003G017082E0AtanSeries.lo = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e7191877d580901
  have hBridge52 : q11EdgeS003G017082E0AtanSeries.hi = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25a7ece506491fee
  have hInt53 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt54 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanH0) - ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanP6) / (13 : Rat))) = q11EdgeS003G017082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt58 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanH0) + ((q11EdgeS003G017082E0AtanDown * q11EdgeS003G017082E0AtanP6) / (13 : Rat))) + (q11EdgeS003G017082E0AtanUp - q11EdgeS003G017082E0AtanDown)) = q11EdgeS003G017082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_8db80e99d3158088 : q11EdgeS003G017082E0AtanShifted.lo = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9714c8920dd7f636 : q11EdgeS003G017082E0AtanShifted.hi = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanShifted_exact : atanS q11EdgeS003G017082E0AtanReduced = q11EdgeS003G017082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G017082E0AtanReduced q11EdgeS003G017082E0AtanRatio q11EdgeS003G017082E0AtanIndex q11EdgeS003G017082E0AtanSeries q11EdgeS003G017082E0AtanShifted
    q11EdgeS003G017082E0AtanIndex_exact q11EdgeS003G017082E0AtanRatio_exact q11EdgeS003G017082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E0AtanSeries.lo = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_0e7191877d580901
  have hBridge5 : q11EdgeS003G017082E0AtanSeries.hi = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_25a7ece506491fee
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt8 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt9 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS003G017082E0AtanSeries.lo) = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt13 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt14 : ((0 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) + (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * 1) * (((9009 * 2 ^ 494 : Nat) : Int) : Int) = (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * 1 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS003G017082E0AtanSeries.hi) = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS003G017082E0AtanShifted.lo = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8db80e99d3158088
  have hBridge17 : q11EdgeS003G017082E0AtanShifted.hi = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9714c8920dd7f636
  have hInt18 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt19 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt20 : (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS003G017082E0AtanSeries.lo) = q11EdgeS003G017082E0AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt23 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt24 : (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) = (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS003G017082E0AtanSeries.hi) = q11EdgeS003G017082E0AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS003G017082E0AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1806a7f1f81ce470 : q11EdgeS003G017082E0AtanPositive.lo = N3.frac (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_11b0f5cb255aa0f5 : q11EdgeS003G017082E0AtanPositive.hi = N3.frac (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS003G017082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G017082E0AtanPositive_exact : atanP q11EdgeS003G017082E0AtanMagnitude = q11EdgeS003G017082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G017082E0AtanMagnitude q11EdgeS003G017082E0AtanReduced q11EdgeS003G017082E0AtanShifted q11EdgeS003G017082E0AtanPositive
    q11EdgeS003G017082E0AtanReduced_exact q11EdgeS003G017082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E0AtanMagnitude = N3.frac (12019693141348611356609) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (1 : Int) * 1465747372950000000000 < (12019693141348611356609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10553945768398611356608 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G017082E0AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G017082E0AtanShifted.lo = N3.frac (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_8db80e99d3158088
  have hBridge24 : q11EdgeS003G017082E0AtanShifted.hi = N3.frac (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481) (((9009 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_9714c8920dd7f636
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (55914079736987120047029337211402696854236971953602606408046330901062404523327712550729215213255806848678883912953302722331220359634405702714526374895481 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063 : Int) * 100000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082E0AtanShifted.hi) = N3.frac (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((9009 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((9009 * 2 ^ 494 : Nat) : Int) - (55914079736474558611157297940841490891447065992215099138658503291397113020235443101023384875988050260847828708728747696674464050307070183923823731466375 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841 : Int) * 200000000000000000000 * ((9009 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082E0AtanShifted.lo) = N3.frac (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G017082E0AtanPositive.lo = N3.frac (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1806a7f1f81ce470
  have hBridge46 : q11EdgeS003G017082E0AtanPositive.hi = N3.frac (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11b0f5cb255aa0f5
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G017082E0AtanShifted.hi) = q11EdgeS003G017082E0AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G017082E0AtanShifted.lo) = q11EdgeS003G017082E0AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G017082E0AtanValue_exact : atanI q11EdgeS003G017082E0AtanArgument = q11EdgeS003G017082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G017082E0AtanArgument q11EdgeS003G017082E0AtanMagnitude q11EdgeS003G017082E0AtanPositive q11EdgeS003G017082E0AtanValue
    q11EdgeS003G017082E0AtanMagnitude_exact q11EdgeS003G017082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E0AtanArgument = N3.frac (12019693141348611356609) (1465747372950000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1465747372950000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1465747372949999999999 rfl
  have hInt7 : (0 : Int) * 1465747372950000000000 ≤ (12019693141348611356609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12019693141348611356609 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G017082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G017082E0AtanPositive.lo = N3.frac (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_1806a7f1f81ce470
  have hBridge10 : q11EdgeS003G017082E0AtanPositive.hi = N3.frac (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_11b0f5cb255aa0f5
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1593687097563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 31443044328697241627938524210032988742599476727739090173387495018891977386785609702845179592774363200930873413616425278262368416026704573765570210971384978296052645888 rfl
  have hInt13 : (63693888267507878209555237999857998363953380916764268734545408898111045984739705476120922150837485588577248277614555976675838720653745868564364099448798752258673071063 : Int) * 1099511627776 < ((1593687097563 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12500444249110217766618990544977378833164774314868292792378356620584544480444497284129566786130322999348627871497250136839335979121276929866255094628615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS003G017082E0AtanPositive.lo) = N3.frac (1593687097563) 1099511627776 := root129_rdn_cert (1593687097563 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1593687097565 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 41245518010567610531885434358986246921294843460615992926294657573886538662008322182823115826039502287519339146927634264886786580309642034271223508266226466087675887615 rfl
  have hInt17 : (63693888267556759877472102742567096959562595984720715842713444059580309582526400396865018621378523188239052170434425307798615727404263082804818475938575410570289228841 : Int) * 1099511627776 ≤ (1593687097565 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2697970567239848862672080396024120654469407581991390039471194065589983205221784804151630552865183912760162138186041150214917814838339469360601797333773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS003G017082E0AtanPositive.hi) = N3.frac (1593687097565) 1099511627776 := root129_rup_cert (1593687097565 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G017082E0AtanValue.lo = N3.frac (1593687097563) (1099511627776) := rfl
  have hBridge20 : q11EdgeS003G017082E0AtanValue.hi = N3.frac (1593687097565) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1593687097563 : Int) * 1099511627776 = (1593687097563 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G017082E0AtanPositive.lo) = q11EdgeS003G017082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1593687097565 : Int) * 1099511627776 = (1593687097565 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G017082E0AtanPositive.hi) = q11EdgeS003G017082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G017082E0 : EV := ⟨⟨((116994540035 : Rat) / 1099511627776), ((116994540563 : Rat) / 1099511627776)⟩, ⟨((1909268128593 : Rat) / 2199023255552), ((954634064519 : Rat) / 1099511627776)⟩, ⟨((1593687097563 : Rat) / 1099511627776), ((1593687097565 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G017082E0AtU_exact : edge q11EdgeS003G017082E0U q11EdgeS003G017082Y = q11EdgeS003G017082E0 := by
  refine q11Edge082_exact q11EdgeS003G017082E0U q11EdgeS003G017082Y q11EdgeS003G017082E0LogArgument q11EdgeS003G017082E0AtanArgument q11EdgeS003G017082E0LogValue q11EdgeS003G017082E0AtanValue q11EdgeS003G017082E0
    q11EdgeS003G017082E0LogArgument_exact q11EdgeS003G017082E0AtanArgument_exact q11EdgeS003G017082E0LogValue_exact q11EdgeS003G017082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G017082E0U = N3.frac (12019693141348611356609) (5081936475708313205000) := rfl
  have hBridge5 : q11EdgeS003G017082Y = N3.frac (293149474590000000) (1016387295141662641) := rfl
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
  have hInt17 : 0 < (5081936475708313205000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5081936475708313204999 rfl
  have hInt18 : (0 : Int) * 5081936475708313205000 ≤ (12019693141348611356609 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12019693141348611356609 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G017082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1016387295141662641 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1016387295141662640 rfl
  have hInt22 : (0 : Int) * 1016387295141662641 ≤ (293149474590000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 293149474590000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G017082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G017082E0LogValue.lo = N3.frac (1909268128593) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G017082E0LogValue.hi = N3.frac (954634064519) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1909268128593 : Int) * (2199023255552 : Int) = (1909268128593 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.lo) = N3.frac (1909268128593) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (954634064519 : Int) * (1099511627776 : Int) = (954634064519 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.hi) = N3.frac (954634064519) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G017082E0AtanValue.lo = N3.frac (1593687097563) (1099511627776) := rfl
  have hBridge37 : q11EdgeS003G017082E0AtanValue.hi = N3.frac (1593687097565) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1909268128593 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-289755126959 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.lo) - (1 : Rat)) = N3.frac (-289755126959) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (12019693141348611356609 : Int) * (-289755126959 : Int) * (11175296493320552269209571164160000 : Int) = (-3482767712179688416112590018722031 : Int) * 5081936475708313205000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.lo) - (1 : Rat))) = N3.frac (-3482767712179688416112590018722031) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (293149474590000000 : Int) * (1593687097563 : Int) * (8730700385406681460319977472 : Int) = (3649910432120746245501328125 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.lo) = N3.frac (3649910432120746245501328125) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (11175296493320552269209571164160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3482767712179688416112590018722031 : Int) * 8730700385406681460319977472 + (3649910432120746245501328125 : Int) * 11175296493320552269209571164160000) * (11175296493320552269209571164160000 : Int) = (1189117640934866778129109981277969 : Int) * 11175296493320552269209571164160000 * 8730700385406681460319977472 := rfl
  have hBridge57 : ((q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.lo)) = N3.frac (1189117640934866778129109981277969) (11175296493320552269209571164160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((954634064519 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-144877563257 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.hi) - (1 : Rat)) = N3.frac (-144877563257) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (5081936475708313205000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (12019693141348611356609 : Int) * (-144877563257 : Int) * (5587648246660276134604785582080000 : Int) = (-1741383853415462484106228982515513 : Int) * 5081936475708313205000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.hi) - (1 : Rat))) = N3.frac (-1741383853415462484106228982515513) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1016387295141662641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (293149474590000000 : Int) * (1593687097565 : Int) * (8730700385406681460319977472 : Int) = (3649910432125326706041796875 : Int) * 1016387295141662641 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.hi) = N3.frac (3649910432125326706041796875) (8730700385406681460319977472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8730700385406681460319977472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (5587648246660276134604785582080000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-1741383853415462484106228982515513 : Int) * 8730700385406681460319977472 + (3649910432125326706041796875 : Int) * 5587648246660276134604785582080000) * (5587648246660276134604785582080000 : Int) = (594558823144746607760521017484487 : Int) * 5587648246660276134604785582080000 * 8730700385406681460319977472 := rfl
  have hBridge77 : ((q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.hi)) = N3.frac (594558823144746607760521017484487) (5587648246660276134604785582080000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11175296493320552269209571164160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (116994540035 : Int) * 11175296493320552269209571164160000 ≤ (1189117640934866778129109981277969 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10665999066093080034569902771666944 rfl
  have hInt80 : (1189117640934866778129109981277969 : Int) * 1099511627776 < ((116994540035 : Int)+1) * 11175296493320552269209571164160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 509297427227472234639668392493055 rfl
  have hBridge81 : (rdn ((q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.lo))) = N3.frac (116994540035) 1099511627776 := root129_rdn_cert (116994540035 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (5587648246660276134604785582080000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((116994540563 : Int)-1) * 5587648246660276134604785582080000 < (594558823144746607760521017484487 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4379388697684499302256717869350911 rfl
  have hInt84 : (594558823144746607760521017484487 : Int) * 1099511627776 ≤ (116994540563 : Int) * 5587648246660276134604785582080000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1208259548975776832348067712729088 rfl
  have hBridge85 : (rup ((q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.hi))) = N3.frac (116994540563) 1099511627776 := root129_rup_cert (116994540563 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G017082E0.g.lo = N3.frac (116994540035) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (116994540035 : Int) * 1099511627776 = (116994540035 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.lo))) = q11EdgeS003G017082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G017082E0.g.hi = N3.frac (116994540563) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (116994540563 : Int) * 1099511627776 = (116994540563 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G017082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS003G017082Y * q11EdgeS003G017082E0AtanValue.hi))) = q11EdgeS003G017082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G017082E0.l.lo = N3.frac (1909268128593) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1909268128593 : Int) * 2199023255552 = (1909268128593 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.lo) = q11EdgeS003G017082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G017082E0.l.hi = N3.frac (954634064519) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (954634064519 : Int) * 1099511627776 = (954634064519 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G017082E0LogValue.hi) = q11EdgeS003G017082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G017082E0.a.lo = N3.frac (1593687097563) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1593687097563 : Int) * 1099511627776 = (1593687097563 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS003G017082E0AtanValue.lo = q11EdgeS003G017082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G017082E0.a.hi = N3.frac (1593687097565) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1593687097565 : Int) * 1099511627776 = (1593687097565 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G017082E0AtanValue.hi = q11EdgeS003G017082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G017082E0_exact : edge (q11EdgeS003G017082X) q11EdgeS003G017082Y = q11EdgeS003G017082E0 := by
  rw [q11EdgeS003G017082E0U_exact]
  exact q11EdgeS003G017082E0AtU_exact

end Li2Lean.P0.Q11Data
end
