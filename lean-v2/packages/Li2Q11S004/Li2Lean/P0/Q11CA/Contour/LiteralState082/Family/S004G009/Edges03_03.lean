/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S004G009.Coordinates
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
def q11EdgeS004G009082P03U : Rat := ((33305617153749395511 : Rat) / 21449918209817601250)
def q11EdgeS004G009082P03LogArgument : Rat := ((1305781476943385413410432350247906951121 : Rat) / 460098991207864727561820794304001562500)
def q11EdgeS004G009082P03AtanArgument : Rat := ((33305617153749395511 : Rat) / 14018464357812500000)
theorem q11EdgeS004G009082P03U_exact : q11EdgeS004G009082X - pinnedEdge 3 = q11EdgeS004G009082P03U := by
  have hBridge1 : q11EdgeS004G009082X = N3.frac (186847264139541585169) (85799672839270405000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (85799672839270405000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((186847264139541585169 : Int) * 32 - (20 : Int) * 85799672839270405000) * (21449918209817601250 : Int) = (33305617153749395511 : Int) * 85799672839270405000 * 32 := rfl
  have hBridge7 : (q11EdgeS004G009082X - pinnedEdge 3) = N3.frac (33305617153749395511) (21449918209817601250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS004G009082P03U = N3.frac (33305617153749395511) (21449918209817601250) := rfl
  have hInt9 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (33305617153749395511 : Int) * 21449918209817601250 = (33305617153749395511 : Int) * 21449918209817601250 := rfl
  have hBridge12 : (q11EdgeS004G009082X - pinnedEdge 3) = q11EdgeS004G009082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS004G009082P03LogArgument_exact : q11EdgeS004G009082P03U ^ 2 + q11EdgeS004G009082Y ^ 2 = q11EdgeS004G009082P03LogArgument := by
  have hBridge1 : q11EdgeS004G009082P03U = N3.frac (33305617153749395511) (21449918209817601250) := rfl
  have hInt2 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (33305617153749395511 : Int) * (33305617153749395511 : Int) * (460098991207864727561820794304001562500 : Int) = (1109264133992125985380647193997906951121 : Int) * 21449918209817601250 * 21449918209817601250 := rfl
  have hBridge6 : (q11EdgeS004G009082P03U * q11EdgeS004G009082P03U) = N3.frac (1109264133992125985380647193997906951121) (460098991207864727561820794304001562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03U ^ 2) = (q11EdgeS004G009082P03U * q11EdgeS004G009082P03U) := pow_two q11EdgeS004G009082P03U
  have hBridge8 : (q11EdgeS004G009082P03U ^ 2) = N3.frac (1109264133992125985380647193997906951121) (460098991207864727561820794304001562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt10 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11214771486250000 : Int) * (11214771486250000 : Int) * (294463354373033425639565308354561 : Int) = (125771099488806033939062500000000 : Int) * 17159934567854081 * 17159934567854081 := rfl
  have hBridge14 : (q11EdgeS004G009082Y * q11EdgeS004G009082Y) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS004G009082Y ^ 2) = (q11EdgeS004G009082Y * q11EdgeS004G009082Y) := pow_two q11EdgeS004G009082Y
  have hBridge16 : (q11EdgeS004G009082Y ^ 2) = N3.frac (125771099488806033939062500000000) (294463354373033425639565308354561) := hBridge15.trans hBridge14
  have hInt17 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (294463354373033425639565308354561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((1109264133992125985380647193997906951121 : Int) * 294463354373033425639565308354561 + (125771099488806033939062500000000 : Int) * 460098991207864727561820794304001562500) * (460098991207864727561820794304001562500 : Int) = (1305781476943385413410432350247906951121 : Int) * 460098991207864727561820794304001562500 * 294463354373033425639565308354561 := rfl
  have hBridge21 : ((q11EdgeS004G009082P03U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = N3.frac (1305781476943385413410432350247906951121) (460098991207864727561820794304001562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS004G009082P03LogArgument = N3.frac (1305781476943385413410432350247906951121) (460098991207864727561820794304001562500) := rfl
  have hInt23 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1305781476943385413410432350247906951121 : Int) * 460098991207864727561820794304001562500 = (1305781476943385413410432350247906951121 : Int) * 460098991207864727561820794304001562500 := rfl
  have hBridge26 : ((q11EdgeS004G009082P03U ^ 2) + (q11EdgeS004G009082Y ^ 2)) = q11EdgeS004G009082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS004G009082P03AtanArgument_exact : q11EdgeS004G009082P03U / q11EdgeS004G009082Y = q11EdgeS004G009082P03AtanArgument := by
  have hBridge1 : q11EdgeS004G009082P03U = N3.frac (33305617153749395511) (21449918209817601250) := rfl
  have hBridge2 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
  have hInt3 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (14018464357812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (11214771486250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (33305617153749395511 : Int) * 17159934567854081 * (14018464357812500000 : Int) = (33305617153749395511 : Int) * 21449918209817601250 * (11214771486250000 : Int) := rfl
  have hBridge8 : (q11EdgeS004G009082P03U / q11EdgeS004G009082Y) = N3.frac (33305617153749395511) (14018464357812500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS004G009082P03AtanArgument = N3.frac (33305617153749395511) (14018464357812500000) := rfl
  have hInt10 : (14018464357812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (14018464357812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (33305617153749395511 : Int) * 14018464357812500000 = (33305617153749395511 : Int) * 14018464357812500000 := rfl
  have hBridge13 : (q11EdgeS004G009082P03U / q11EdgeS004G009082Y) = q11EdgeS004G009082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS004G009082P03LogK : Int := 2
def q11EdgeS004G009082P03LogDown : Rat := ((780115771099 : Rat) / 1099511627776)
def q11EdgeS004G009082P03LogUp : Rat := ((195028942775 : Rat) / 274877906944)
def q11EdgeS004G009082P03LogY : Rat := ((-319395856677 : Rat) / 1879627398875)
theorem q11EdgeS004G009082P03LogK_exact : logRed q11EdgeS004G009082P03LogArgument = q11EdgeS004G009082P03LogK := by
  have hBridge1 : q11EdgeS004G009082P03LogArgument = N3.frac (1305781476943385413410432350247906951121) (460098991207864727561820794304001562500) := rfl
  have hInt2 : (460098991207864727561820794304001562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (8941316316357551673370933792209097781 : Int) * 1305781476943385413410432350247906951121 + (-25375854867103173018569552907052225201 : Int) * 460098991207864727561820794304001562500 = 1 := rfl
  have hBridge4 : q11EdgeS004G009082P03LogArgument.num = (1305781476943385413410432350247906951121 : Int) ∧ q11EdgeS004G009082P03LogArgument.den = (460098991207864727561820794304001562500 : Nat) := N3.canonical hInt2 (8941316316357551673370933792209097781) (-25375854867103173018569552907052225201) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 129 ≤ 1305781476943385413410432350247906951121 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (1305781476943385413410432350247906951121 : Nat) < 2 ^ (129 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 1305781476943385413410432350247906951121 = 129 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 460098991207864727561820794304001562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (460098991207864727561820794304001562500 : Nat) < 2 ^ (128 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 460098991207864727561820794304001562500 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (920197982415729455123641588608003125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1305781476943385413410432350247906951121 : Int) * 1 * (920197982415729455123641588608003125000 : Int) = (1305781476943385413410432350247906951121 : Int) * 460098991207864727561820794304001562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS004G009082P03LogArgument / pow2z (1 : Int)) = N3.frac (1305781476943385413410432350247906951121) (920197982415729455123641588608003125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (920197982415729455123641588608003125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 920197982415729455123641588608003124999 rfl
  have hInt41 : (4 : Int) * 920197982415729455123641588608003125000 < (1305781476943385413410432350247906951121 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 236552501167238419736730696311708353362 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS004G009082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (129 : Int) - 128 = 1 := rfl
  have he : (Nat.log2 q11EdgeS004G009082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS004G009082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1305781476943385413410432350247906951121 : Int) - (Nat.log2 460098991207864727561820794304001562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS004G009082P03LogArgument (1) he hBridge42
theorem q11EdgeS004G009082P03LogDown_exact : rdn (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK) = q11EdgeS004G009082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogArgument = N3.frac (1305781476943385413410432350247906951121) (460098991207864727561820794304001562500) := rfl
  have hInt10 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1305781476943385413410432350247906951121 : Int) * 1 * (1840395964831458910247283177216006250000 : Int) = (1305781476943385413410432350247906951121 : Int) * 460098991207864727561820794304001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK) = N3.frac (1305781476943385413410432350247906951121) (1840395964831458910247283177216006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1840395964831458910247283177216006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (780115771099 : Int) * 1840395964831458910247283177216006250000 ≤ (1305781476943385413410432350247906951121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1789455554345624437330145160082609186896 rfl
  have hInt18 : (1305781476943385413410432350247906951121 : Int) * 1099511627776 < ((780115771099 : Int)+1) * 1840395964831458910247283177216006250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 50940410485834472917138017133397063103 rfl
  have hBridge19 : (rdn (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK)) = N3.frac (780115771099) 1099511627776 := root129_rdn_cert (780115771099 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P03LogDown = N3.frac (780115771099) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780115771099 : Int) * 1099511627776 = (780115771099 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK)) = q11EdgeS004G009082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P03LogUp_exact : rup (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK) = q11EdgeS004G009082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS004G009082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS004G009082P03LogK]
  have hBridge8 : pow2z q11EdgeS004G009082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogArgument = N3.frac (1305781476943385413410432350247906951121) (460098991207864727561820794304001562500) := rfl
  have hInt10 : (460098991207864727561820794304001562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1840395964831458910247283177216006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1305781476943385413410432350247906951121 : Int) * 1 * (1840395964831458910247283177216006250000 : Int) = (1305781476943385413410432350247906951121 : Int) * 460098991207864727561820794304001562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK) = N3.frac (1305781476943385413410432350247906951121) (1840395964831458910247283177216006250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1840395964831458910247283177216006250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((780115771100 : Int)-1) * 1840395964831458910247283177216006250000 < (1305781476943385413410432350247906951121 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1789455554345624437330145160082609186895 rfl
  have hInt18 : (1305781476943385413410432350247906951121 : Int) * 1099511627776 ≤ (780115771100 : Int) * 1840395964831458910247283177216006250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 50940410485834472917138017133397063104 rfl
  have hBridge19 : (rup (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK)) = N3.frac (780115771100) 1099511627776 := root129_rup_cert (780115771100 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS004G009082P03LogUp = N3.frac (195028942775) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (780115771100 : Int) * 274877906944 = (195028942775 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS004G009082P03LogArgument / pow2z q11EdgeS004G009082P03LogK)) = q11EdgeS004G009082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS004G009082P03LogY_exact : logCoordinate q11EdgeS004G009082P03LogDown = q11EdgeS004G009082P03LogY := by
  have hBridge1 : q11EdgeS004G009082P03LogDown = N3.frac (780115771099) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((780115771099 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-319395856677 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS004G009082P03LogDown - (1 : Rat)) = N3.frac (-319395856677) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((780115771099 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1879627398875 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS004G009082P03LogDown + (1 : Rat)) = N3.frac (1879627398875) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-319395856677 : Int) * 1099511627776 * (1879627398875 : Int) = (-319395856677 : Int) * 1099511627776 * (1879627398875 : Int) := rfl
  have hBridge19 : ((q11EdgeS004G009082P03LogDown - (1 : Rat)) / (q11EdgeS004G009082P03LogDown + (1 : Rat))) = N3.frac (-319395856677) (1879627398875) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS004G009082P03LogDown = ((q11EdgeS004G009082P03LogDown - (1 : Rat)) / (q11EdgeS004G009082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS004G009082P03LogDown = N3.frac (-319395856677) (1879627398875) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt23 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-319395856677 : Int) * 1879627398875 = (-319395856677 : Int) * 1879627398875 := rfl
  have hBridge26 : logCoordinate q11EdgeS004G009082P03LogDown = q11EdgeS004G009082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS004G009082P03LogH0 : Rat := ((42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668 : Rat) / 42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125)
def q11EdgeS004G009082P03LogH1 : Rat := ((12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701 : Rat) / 35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375)
def q11EdgeS004G009082P03LogH2 : Rat := ((693456284915702641887745734287461556816017683235071050504491575431648071648 : Rat) / 3395637547592929258864135505756214110542983770309860801307187488555908203125)
def q11EdgeS004G009082P03LogH3 : Rat := ((140459306292041253578608792723065618729556505599687 : Rat) / 961120395210329346401116653709842411028026611328125)
def q11EdgeS004G009082P03LogH4 : Rat := ((39781114163979494393262836 : Rat) / 349766916701558236775296875)
def q11EdgeS004G009082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P03LogP1 : Rat := ((102013713262434725482329 : Rat) / 3532999158601598351265625)
def q11EdgeS004G009082P03LogP2 : Rat := ((10406797693590250602048179494139382181691264241 : Rat) / 12482083054679601901313203294933018325039306640625)
def q11EdgeS004G009082P03LogP3 : Rat := ((1061636075894082860382912199268910520810770726639337867302134515097289 : Rat) / 44099188929778302063170590983846936500558230783244945471521915435791015625)
def q11EdgeS004G009082P03LogP4 : Rat := ((108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081 : Rat) / 155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625)
def q11EdgeS004G009082P03LogP5 : Rat := ((11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649 : Rat) / 550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625)
def q11EdgeS004G009082P03LogP6 : Rat := ((1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521 : Rat) / 1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625)
theorem q11EdgeS004G009082P03LogH6_exact : hsum (q11EdgeS004G009082P03LogY ^ 2) 6 0 = q11EdgeS004G009082P03LogH6 := by
  have hBridge1 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt2 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge6 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge8 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS004G009082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS004G009082P03LogH5_exact : hsum (q11EdgeS004G009082P03LogY ^ 2) 5 1 = q11EdgeS004G009082P03LogH5 := by
  have hBridge1 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt2 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge6 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge8 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102013713262434725482329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3532999158601598351265625 * 1 := rfl
  have hBridge23 : ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH6)) = q11EdgeS004G009082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 5 0 q11EdgeS004G009082P03LogH6 q11EdgeS004G009082P03LogH5 q11EdgeS004G009082P03LogH6_exact hBridge32
theorem q11EdgeS004G009082P03LogH4_exact : hsum (q11EdgeS004G009082P03LogY ^ 2) 4 2 = q11EdgeS004G009082P03LogH4 := by
  have hBridge1 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt2 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge6 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge8 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogH4 = N3.frac (39781114163979494393262836) (349766916701558236775296875) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (38862990744617581863921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102013713262434725482329 : Int) * (1 : Int) * (38862990744617581863921875 : Int) = (102013713262434725482329 : Int) * 3532999158601598351265625 * 11 := rfl
  have hBridge23 : ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH5) = N3.frac (102013713262434725482329) (38862990744617581863921875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (38862990744617581863921875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (349766916701558236775296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 38862990744617581863921875 + (102013713262434725482329 : Int) * 9) * (349766916701558236775296875 : Int) = (39781114163979494393262836 : Int) * 9 * 38862990744617581863921875 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH5)) = N3.frac (39781114163979494393262836) (349766916701558236775296875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (349766916701558236775296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (349766916701558236775296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (39781114163979494393262836 : Int) * 349766916701558236775296875 = (39781114163979494393262836 : Int) * 349766916701558236775296875 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH5)) = q11EdgeS004G009082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 4 1 q11EdgeS004G009082P03LogH5 q11EdgeS004G009082P03LogH4 q11EdgeS004G009082P03LogH5_exact hBridge32
theorem q11EdgeS004G009082P03LogH3_exact : hsum (q11EdgeS004G009082P03LogY ^ 2) 3 3 = q11EdgeS004G009082P03LogH3 := by
  have hBridge1 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt2 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge6 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge8 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogH3 = N3.frac (140459306292041253578608792723065618729556505599687) (961120395210329346401116653709842411028026611328125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P03LogH4 = N3.frac (39781114163979494393262836) (349766916701558236775296875) := rfl
  have hInt19 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (349766916701558236775296875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (137302913601475620914445236244263201575432373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102013713262434725482329 : Int) * (39781114163979494393262836 : Int) * (137302913601475620914445236244263201575432373046875 : Int) = (450913241509376094880508068400345307732018936116 : Int) * 3532999158601598351265625 * 349766916701558236775296875 := rfl
  have hBridge23 : ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH4) = N3.frac (450913241509376094880508068400345307732018936116) (137302913601475620914445236244263201575432373046875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (137302913601475620914445236244263201575432373046875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (961120395210329346401116653709842411028026611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 137302913601475620914445236244263201575432373046875 + (450913241509376094880508068400345307732018936116 : Int) * 7) * (961120395210329346401116653709842411028026611328125 : Int) = (140459306292041253578608792723065618729556505599687 : Int) * 7 * 137302913601475620914445236244263201575432373046875 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH4)) = N3.frac (140459306292041253578608792723065618729556505599687) (961120395210329346401116653709842411028026611328125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (961120395210329346401116653709842411028026611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (961120395210329346401116653709842411028026611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (140459306292041253578608792723065618729556505599687 : Int) * 961120395210329346401116653709842411028026611328125 = (140459306292041253578608792723065618729556505599687 : Int) * 961120395210329346401116653709842411028026611328125 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH4)) = q11EdgeS004G009082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 3 2 q11EdgeS004G009082P03LogH4 q11EdgeS004G009082P03LogH3 q11EdgeS004G009082P03LogH4_exact hBridge32
theorem q11EdgeS004G009082P03LogH2_exact : hsum (q11EdgeS004G009082P03LogY ^ 2) 2 4 = q11EdgeS004G009082P03LogH2 := by
  have hBridge1 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt2 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge6 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge8 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogH2 = N3.frac (693456284915702641887745734287461556816017683235071050504491575431648071648) (3395637547592929258864135505756214110542983770309860801307187488555908203125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P03LogH3 = N3.frac (140459306292041253578608792723065618729556505599687) (961120395210329346401116653709842411028026611328125) := rfl
  have hInt19 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (961120395210329346401116653709842411028026611328125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102013713262434725482329 : Int) * (140459306292041253578608792723065618729556505599687 : Int) * (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) = (14328775397116790114918633136218734707420929173098890243054077720466431023 : Int) * 3532999158601598351265625 * 961120395210329346401116653709842411028026611328125 := rfl
  have hBridge23 : ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH3) = N3.frac (14328775397116790114918633136218734707420929173098890243054077720466431023) (3395637547592929258864135505756214110542983770309860801307187488555908203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 3395637547592929258864135505756214110542983770309860801307187488555908203125 + (14328775397116790114918633136218734707420929173098890243054077720466431023 : Int) * 5) * (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) = (693456284915702641887745734287461556816017683235071050504491575431648071648 : Int) * 5 * 3395637547592929258864135505756214110542983770309860801307187488555908203125 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH3)) = N3.frac (693456284915702641887745734287461556816017683235071050504491575431648071648) (3395637547592929258864135505756214110542983770309860801307187488555908203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (693456284915702641887745734287461556816017683235071050504491575431648071648 : Int) * 3395637547592929258864135505756214110542983770309860801307187488555908203125 = (693456284915702641887745734287461556816017683235071050504491575431648071648 : Int) * 3395637547592929258864135505756214110542983770309860801307187488555908203125 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH3)) = q11EdgeS004G009082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 2 3 q11EdgeS004G009082P03LogH3 q11EdgeS004G009082P03LogH2 q11EdgeS004G009082P03LogH3_exact hBridge32
theorem q11EdgeS004G009082P03LogH1_exact : hsum (q11EdgeS004G009082P03LogY ^ 2) 1 5 = q11EdgeS004G009082P03LogH1 := by
  have hBridge1 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt2 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge6 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge8 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogH1 = N3.frac (12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701) (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P03LogH2 = N3.frac (693456284915702641887745734287461556816017683235071050504491575431648071648) (3395637547592929258864135505756214110542983770309860801307187488555908203125) := rfl
  have hInt19 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3395637547592929258864135505756214110542983770309860801307187488555908203125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11996784598561813948448111263206296493505355993934488734066653777510657730476205391705036163330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102013713262434725482329 : Int) * (693456284915702641887745734287461556816017683235071050504491575431648071648 : Int) * (11996784598561813948448111263206296493505355993934488734066653777510657730476205391705036163330078125 : Int) = (70742050609423728268726419007265334962289978624687971213219683418697940080104744090094559549908192 : Int) * 3532999158601598351265625 * 3395637547592929258864135505756214110542983770309860801307187488555908203125 := rfl
  have hBridge23 : ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH2) = N3.frac (70742050609423728268726419007265334962289978624687971213219683418697940080104744090094559549908192) (11996784598561813948448111263206296493505355993934488734066653777510657730476205391705036163330078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11996784598561813948448111263206296493505355993934488734066653777510657730476205391705036163330078125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11996784598561813948448111263206296493505355993934488734066653777510657730476205391705036163330078125 + (70742050609423728268726419007265334962289978624687971213219683418697940080104744090094559549908192 : Int) * 3) * (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 : Int) = (12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701 : Int) * 3 * 11996784598561813948448111263206296493505355993934488734066653777510657730476205391705036163330078125 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH2)) = N3.frac (12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701) (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701 : Int) * 35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 = (12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701 : Int) * 35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH2)) = q11EdgeS004G009082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 1 4 q11EdgeS004G009082P03LogH2 q11EdgeS004G009082P03LogH1 q11EdgeS004G009082P03LogH2_exact hBridge32
theorem q11EdgeS004G009082P03LogH0_exact : hsum (q11EdgeS004G009082P03LogY ^ 2) 0 6 = q11EdgeS004G009082P03LogH0 := by
  have hBridge1 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt2 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge6 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge8 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS004G009082P03LogH0 = N3.frac (42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668) (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS004G009082P03LogH1 = N3.frac (12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701) (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375) := rfl
  have hInt19 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (102013713262434725482329 : Int) * (12209010750390085133254290520228092498392225929808552647706312827766751550716519623975319841979802701 : Int) * (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) = (415162173969425722506265176682082260884004193951956738477567554115824433790525981512869695541182535921947944817822827323543 : Int) * 3532999158601598351265625 * 35990353795685441845344333789618889480516067981803466202199961332531973191428616175115108489990234375 := rfl
  have hBridge23 : ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH1) = N3.frac (415162173969425722506265176682082260884004193951956738477567554115824433790525981512869695541182535921947944817822827323543) (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 + (415162173969425722506265176682082260884004193951956738477567554115824433790525981512869695541182535921947944817822827323543 : Int) * 1) * (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) = (42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668 : Int) * 1 * 42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH1)) = N3.frac (42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668) (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668 : Int) * 42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 = (42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668 : Int) * 42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS004G009082P03LogY ^ 2) * q11EdgeS004G009082P03LogH1)) = q11EdgeS004G009082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 0 5 q11EdgeS004G009082P03LogH1 q11EdgeS004G009082P03LogH0 q11EdgeS004G009082P03LogH1_exact hBridge32
theorem q11EdgeS004G009082P03LogP0_exact : (q11EdgeS004G009082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P03LogP0 := by
  have hBridge1 : q11EdgeS004G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS004G009082P03LogP1_exact : (q11EdgeS004G009082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P03LogP1 := by
  have hBridge1 : q11EdgeS004G009082P03LogP1 = N3.frac (102013713262434725482329) (3532999158601598351265625) := rfl
  have hBridge2 : q11EdgeS004G009082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt4 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge8 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge10 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (102013713262434725482329 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1 * 3532999158601598351265625 := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogP0 * (q11EdgeS004G009082P03LogY ^ 2)) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102013713262434725482329 : Int) * 3532999158601598351265625 = (102013713262434725482329 : Int) * 3532999158601598351265625 := rfl
  have hBridge19 : (q11EdgeS004G009082P03LogP0 * (q11EdgeS004G009082P03LogY ^ 2)) = q11EdgeS004G009082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 0 q11EdgeS004G009082P03LogP0 q11EdgeS004G009082P03LogP1 q11EdgeS004G009082P03LogP0_exact hBridge19
theorem q11EdgeS004G009082P03LogP2_exact : (q11EdgeS004G009082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P03LogP2 := by
  have hBridge1 : q11EdgeS004G009082P03LogP2 = N3.frac (10406797693590250602048179494139382181691264241) (12482083054679601901313203294933018325039306640625) := rfl
  have hBridge2 : q11EdgeS004G009082P03LogP1 = N3.frac (102013713262434725482329) (3532999158601598351265625) := rfl
  have hBridge3 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt4 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge8 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge10 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge9.trans hBridge8
  have hInt11 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (12482083054679601901313203294933018325039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102013713262434725482329 : Int) * (102013713262434725482329 : Int) * (12482083054679601901313203294933018325039306640625 : Int) = (10406797693590250602048179494139382181691264241 : Int) * 3532999158601598351265625 * 3532999158601598351265625 := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogP1 * (q11EdgeS004G009082P03LogY ^ 2)) = N3.frac (10406797693590250602048179494139382181691264241) (12482083054679601901313203294933018325039306640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (12482083054679601901313203294933018325039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (12482083054679601901313203294933018325039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10406797693590250602048179494139382181691264241 : Int) * 12482083054679601901313203294933018325039306640625 = (10406797693590250602048179494139382181691264241 : Int) * 12482083054679601901313203294933018325039306640625 := rfl
  have hBridge19 : (q11EdgeS004G009082P03LogP1 * (q11EdgeS004G009082P03LogY ^ 2)) = q11EdgeS004G009082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 1 q11EdgeS004G009082P03LogP1 q11EdgeS004G009082P03LogP2 q11EdgeS004G009082P03LogP1_exact hBridge19
theorem q11EdgeS004G009082P03LogP3_exact : (q11EdgeS004G009082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P03LogP3 := by
  have hBridge1 : q11EdgeS004G009082P03LogP3 = N3.frac (1061636075894082860382912199268910520810770726639337867302134515097289) (44099188929778302063170590983846936500558230783244945471521915435791015625) := rfl
  have hBridge2 : q11EdgeS004G009082P03LogP2 = N3.frac (10406797693590250602048179494139382181691264241) (12482083054679601901313203294933018325039306640625) := rfl
  have hBridge3 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt4 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge8 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge10 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge9.trans hBridge8
  have hInt11 : (12482083054679601901313203294933018325039306640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44099188929778302063170590983846936500558230783244945471521915435791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (10406797693590250602048179494139382181691264241 : Int) * (102013713262434725482329 : Int) * (44099188929778302063170590983846936500558230783244945471521915435791015625 : Int) = (1061636075894082860382912199268910520810770726639337867302134515097289 : Int) * 12482083054679601901313203294933018325039306640625 * 3532999158601598351265625 := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogP2 * (q11EdgeS004G009082P03LogY ^ 2)) = N3.frac (1061636075894082860382912199268910520810770726639337867302134515097289) (44099188929778302063170590983846936500558230783244945471521915435791015625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44099188929778302063170590983846936500558230783244945471521915435791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44099188929778302063170590983846936500558230783244945471521915435791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1061636075894082860382912199268910520810770726639337867302134515097289 : Int) * 44099188929778302063170590983846936500558230783244945471521915435791015625 = (1061636075894082860382912199268910520810770726639337867302134515097289 : Int) * 44099188929778302063170590983846936500558230783244945471521915435791015625 := rfl
  have hBridge19 : (q11EdgeS004G009082P03LogP2 * (q11EdgeS004G009082P03LogY ^ 2)) = q11EdgeS004G009082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 2 q11EdgeS004G009082P03LogP2 q11EdgeS004G009082P03LogP3 q11EdgeS004G009082P03LogP2_exact hBridge19
theorem q11EdgeS004G009082P03LogP4_exact : (q11EdgeS004G009082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P03LogP4 := by
  have hBridge1 : q11EdgeS004G009082P03LogP4 = N3.frac (108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081) (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625) := rfl
  have hBridge2 : q11EdgeS004G009082P03LogP3 = N3.frac (1061636075894082860382912199268910520810770726639337867302134515097289) (44099188929778302063170590983846936500558230783244945471521915435791015625) := rfl
  have hBridge3 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt4 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge8 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge10 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge9.trans hBridge8
  have hInt11 : (44099188929778302063170590983846936500558230783244945471521915435791015625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1061636075894082860382912199268910520810770726639337867302134515097289 : Int) * (102013713262434725482329 : Int) * (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 : Int) = (108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081 : Int) * 44099188929778302063170590983846936500558230783244945471521915435791015625 * 3532999158601598351265625 := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogP3 * (q11EdgeS004G009082P03LogY ^ 2)) = N3.frac (108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081) (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081 : Int) * 155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 = (108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081 : Int) * 155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 := rfl
  have hBridge19 : (q11EdgeS004G009082P03LogP3 * (q11EdgeS004G009082P03LogY ^ 2)) = q11EdgeS004G009082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 3 q11EdgeS004G009082P03LogP3 q11EdgeS004G009082P03LogP4 q11EdgeS004G009082P03LogP3_exact hBridge19
theorem q11EdgeS004G009082P03LogP5_exact : (q11EdgeS004G009082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P03LogP5 := by
  have hBridge1 : q11EdgeS004G009082P03LogP5 = N3.frac (11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649) (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625) := rfl
  have hBridge2 : q11EdgeS004G009082P03LogP4 = N3.frac (108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081) (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625) := rfl
  have hBridge3 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt4 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge8 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge10 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge9.trans hBridge8
  have hInt11 : (155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (108301438235315359456722106642137497372581883955942602980775075907276364704593625492885306081 : Int) * (102013713262434725482329 : Int) * (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 : Int) = (11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649 : Int) * 155802397383919661668157289132549305110459168752395957585281217889748801694496173918247222900390625 * 3532999158601598351265625 := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogP4 * (q11EdgeS004G009082P03LogY ^ 2)) = N3.frac (11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649) (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649 : Int) * 550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 = (11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649 : Int) * 550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 := rfl
  have hBridge19 : (q11EdgeS004G009082P03LogP4 * (q11EdgeS004G009082P03LogY ^ 2)) = q11EdgeS004G009082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 4 q11EdgeS004G009082P03LogP4 q11EdgeS004G009082P03LogP5 q11EdgeS004G009082P03LogP4_exact hBridge19
theorem q11EdgeS004G009082P03LogP6_exact : (q11EdgeS004G009082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P03LogP6 := by
  have hBridge1 : q11EdgeS004G009082P03LogP6 = N3.frac (1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521) (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625) := rfl
  have hBridge2 : q11EdgeS004G009082P03LogP5 = N3.frac (11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649) (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625) := rfl
  have hBridge3 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hInt4 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge8 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge10 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge9.trans hBridge8
  have hInt11 : (550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11048231866046745756736280957648845832956166888638119571133489746787832766352203750191121211044572301265939521742649 : Int) * (102013713262434725482329 : Int) * (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 : Int) = (1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521 : Int) * 550449738865500032802642372098004239830113502502076346575640108079923352005498858092988428798045680300332605838775634765625 * 3532999158601598351265625 := rfl
  have hBridge15 : (q11EdgeS004G009082P03LogP5 * (q11EdgeS004G009082P03LogY ^ 2)) = N3.frac (1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521) (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521 : Int) * 1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 = (1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521 : Int) * 1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 := rfl
  have hBridge19 : (q11EdgeS004G009082P03LogP5 * (q11EdgeS004G009082P03LogY ^ 2)) = q11EdgeS004G009082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03LogY ^ 2) 5 q11EdgeS004G009082P03LogP5 q11EdgeS004G009082P03LogP6 q11EdgeS004G009082P03LogP5_exact hBridge19
def q11EdgeS004G009082P03LogPositive : QI := ⟨((1146917410957 : Rat) / 1099511627776), ((1146917411405 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P03LogPositive_exact : logPos q11EdgeS004G009082P03LogArgument q11EdgeS004G009082P03LogK = q11EdgeS004G009082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS004G009082P03LogArgument q11EdgeS004G009082P03LogK q11EdgeS004G009082P03LogDown q11EdgeS004G009082P03LogUp q11EdgeS004G009082P03LogY q11EdgeS004G009082P03LogH0 q11EdgeS004G009082P03LogP6 q11EdgeS004G009082P03LogPositive
    q11EdgeS004G009082P03LogDown_exact q11EdgeS004G009082P03LogUp_exact q11EdgeS004G009082P03LogY_exact q11EdgeS004G009082P03LogH0_exact q11EdgeS004G009082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P03LogDown = N3.frac (780115771099) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P03LogUp = N3.frac (195028942775) (274877906944) := rfl
  have hBridge6 : q11EdgeS004G009082P03LogY = N3.frac (-319395856677) (1879627398875) := rfl
  have hBridge7 : q11EdgeS004G009082P03LogH0 = N3.frac (42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668) (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125) := rfl
  have hBridge8 : q11EdgeS004G009082P03LogP6 = N3.frac (1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521) (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (780115771099 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 780115771098 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS004G009082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1879627398875 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1879627398874 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-319395856677 : Int) * 1 < (0 : Int) * 1879627398875 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 319395856676 rfl
  have hBridge16 : q11EdgeS004G009082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS004G009082P03LogY) = N3.frac (319395856677) (1879627398875) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-319395856677) (1879627398875))
  have hInt18 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-319395856677 : Int) * (42799792066612928248309727828228408727802743886611835424801855876269922538213938054672978712990699919047558594403546704276668 : Int) * (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 : Int) = (-13670076252713304467632418496929719308845061091535611726471924970580718424381271014474086899119049509378029527164874777459626355483112236 : Int) * 1879627398875 * 42384629892643502525803462651546326466918739692659878686324288322154098104423412073160109017449517383125610649585723876953125 := rfl
  have hBridge22 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0) = N3.frac (-13670076252713304467632418496929719308845061091535611726471924970580718424381271014474086899119049509378029527164874777459626355483112236) (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-13670076252713304467632418496929719308845061091535611726471924970580718424381271014474086899119049509378029527164874777459626355483112236 : Int) * (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 : Int) = (-27340152505426608935264836993859438617690122183071223452943849941161436848762542028948173798238099018756059054329749554919252710966224472 : Int) * 1 * 79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) = N3.frac (-27340152505426608935264836993859438617690122183071223452943849941161436848762542028948173798238099018756059054329749554919252710966224472) (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3655383701077232911961457671163674922896531051971631514602445407058868586698075378035288266095476944167978173256759921750050037279417665558867156505584716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (319395856677 : Int) * (1127071157639786863042759969833418138328601511318689847027060461114727538332479271751579169058981104037175688273673358698199954669135149521 : Int) * (3655383701077232911961457671163674922896531051971631514602445407058868586698075378035288266095476944167978173256759921750050037279417665558867156505584716796875 : Int) = (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717 : Int) * 1879627398875 * 1944738464264281146496786523208035678510310708545603805156410088435521814689463145494119900984823818154547528239174365631784894503653049468994140625 := rfl
  have hBridge32 : ((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) = N3.frac (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717) (3655383701077232911961457671163674922896531051971631514602445407058868586698075378035288266095476944167978173256759921750050037279417665558867156505584716796875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1879627398875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-319395856677 : Int) * (-319395856677 : Int) * (3532999158601598351265625 : Int) = (102013713262434725482329 : Int) * 1879627398875 * 1879627398875 := rfl
  have hBridge37 : (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) = N3.frac (102013713262434725482329) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS004G009082P03LogY ^ 2) = (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogY) := pow_two q11EdgeS004G009082P03LogY
  have hBridge39 : (q11EdgeS004G009082P03LogY ^ 2) = N3.frac (102013713262434725482329) (3532999158601598351265625) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3532999158601598351265625 - (102013713262434725482329 : Int) * 1) * (3532999158601598351265625 : Int) = (3430985445339163625783296 : Int) * 1 * 3532999158601598351265625 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2)) = N3.frac (3430985445339163625783296) (3532999158601598351265625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (3655383701077232911961457671163674922896531051971631514602445407058868586698075378035288266095476944167978173256759921750050037279417665558867156505584716796875 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3532999158601598351265625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (3549836190872484360724920597552377309058556340726961498947689552366159340588258108646362651810468135908197572007889278048516608000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3430985445339163625783296 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717 : Int) * 3532999158601598351265625 * (3549836190872484360724920597552377309058556340726961498947689552366159340588258108646362651810468135908197572007889278048516608000000000000000000000000000000000 : Int) = (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717 : Int) * 3655383701077232911961457671163674922896531051971631514602445407058868586698075378035288266095476944167978173256759921750050037279417665558867156505584716796875 * (3430985445339163625783296 : Int) := rfl
  have hBridge50 : (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))) = N3.frac (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717) (3549836190872484360724920597552377309058556340726961498947689552366159340588258108646362651810468135908197572007889278048516608000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (3549836190872484360724920597552377309058556340726961498947689552366159340588258108646362651810468135908197572007889278048516608000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717 : Int) * (1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 : Int) = (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717 : Int) * 1 * 3549836190872484360724920597552377309058556340726961498947689552366159340588258108646362651810468135908197572007889278048516608000000000000000000000000000000000 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2)))) = N3.frac (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717) (1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS004G009082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS004G009082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS004G009082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((195028942775 : Int) * 1099511627776 - (780115771099 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS004G009082P03LogUp - q11EdgeS004G009082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (780115771099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (780115771099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (780115771099 : Int) = (1 : Int) * 1099511627776 * (780115771099 : Int) := rfl
  have hBridge77 : ((q11EdgeS004G009082P03LogUp - q11EdgeS004G009082P03LogDown) / q11EdgeS004G009082P03LogDown) = N3.frac (1) (780115771099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-27340152505426608935264836993859438617690122183071223452943849941161436848762542028948173798238099018756059054329749554919252710966224472 : Int) * 1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 - (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717 : Int) * 79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375) * (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 : Int) = (-191436051785528510504235149041329778935710618315637691497108124583399582048623699887529062383898726889718669830828526005316814093023653934966193837667106263437 : Int) * 79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 * 1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) = N3.frac (-191436051785528510504235149041329778935710618315637691497108124583399582048623699887529062383898726889718669830828526005316814093023653934966193837667106263437) (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS004G009082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-191436051785528510504235149041329778935710618315637691497108124583399582048623699887529062383898726889718669830828526005316814093023653934966193837667106263437 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000) * (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 : Int) = (581882474462531557598385803507941585218021996082593522262387500439067104443368232147492205925551011133896190647152993267803179837933688866423985387932893736563 : Int) * 557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) + ((q11EdgeS004G009082P03LogK : Rat) * L2.lo)) = N3.frac (581882474462531557598385803507941585218021996082593522262387500439067104443368232147492205925551011133896190647152993267803179837933688866423985387932893736563) (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-27340152505426608935264836993859438617690122183071223452943849941161436848762542028948173798238099018756059054329749554919252710966224472 : Int) * 1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 + (359981857930297838501232791447427263274614168638989855652470057578813048487145573054440715029181081664708992211727005627083484019390987171952281201717 : Int) * 79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375) * (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) = (-6700261804573896993181677769419420850906471849005807492341007536064644104967942429346314576238759710498169647455400581528094369459991239297215066535398532782521 : Int) * 79667311637389077150245455073194232113576039424507504705248774093706045456938946166726206913880068345468488362676813267171382904052734375 * 1774918095436242180362460298776188654529278170363480749473844776183079670294129054323181325905234067954098786003944639024258304000000000000000000000000000000000 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) = N3.frac (-6700261804573896993181677769419420850906471849005807492341007536064644104967942429346314576238759710498169647455400581528094369459991239297215066535398532782521) (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (780115771099 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-6700261804573896993181677769419420850906471849005807492341007536064644104967942429346314576238759710498169647455400581528094369459991239297215066535398532782521 : Int) * 780115771099 + (1 : Int) * 19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000) * (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) = (-6700261804548869811610545331682246900156336515470089674050724279845902373912285505575797207549037662711655801914095384741534113459991239297215066535398532782521 : Int) * 19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 * 780115771099 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) + ((q11EdgeS004G009082P03LogUp - q11EdgeS004G009082P03LogDown) / q11EdgeS004G009082P03LogDown)) = N3.frac (-6700261804548869811610545331682246900156336515470089674050724279845902373912285505575797207549037662711655801914095384741534113459991239297215066535398532782521) (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS004G009082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-6700261804548869811610545331682246900156336515470089674050724279845902373912285505575797207549037662711655801914095384741534113459991239297215066535398532782521 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000) * (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Int) = (20365886614133232572020236205641848173192279115041078957931266715688428229795856700725974936028174007309974303985172939312655847415602540809974889048601467217479 : Int) * 19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) + ((q11EdgeS004G009082P03LogUp - q11EdgeS004G009082P03LogDown) / q11EdgeS004G009082P03LogDown)) + ((q11EdgeS004G009082P03LogK : Rat) * L2.hi)) = N3.frac (20365886614133232572020236205641848173192279115041078957931266715688428229795856700725974936028174007309974303985172939312655847415602540809974889048601467217479) (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1146917410957 : Int) * 557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 ≤ (581882474462531557598385803507941585218021996082593522262387500439067104443368232147492205925551011133896190647152993267803179837933688866423985387932893736563 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250323370140003777124925026700975112866401948134634857195569768547365785876228116227116147756677291500508568922041236630585369070164406055334820142419057573888 rfl
  have hInt115 : (581882474462531557598385803507941585218021996082593522262387500439067104443368232147492205925551011133896190647152993267803179837933688866423985387932893736563 : Int) * 1099511627776 < ((1146917410957 : Int)+1) * 557831401422818970971058951043945005709201710685665378406065501086110753521011988501571273855930707071288189886954029407624038400000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 307508031282815193846133924342969892842799762551030521210495732538744967644783872274455126099253415570779620964912792777038669329835593944665179857580942426111 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) + ((q11EdgeS004G009082P03LogK : Rat) * L2.lo))) = N3.frac (1146917410957) 1099511627776 := root129_rdn_cert (1146917410957 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1146917411405 : Int)-1) * 19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 < (20365886614133232572020236205641848173192279115041078957931266715688428229795856700725974936028174007309974303985172939312655847415602540809974889048601467217479 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16699968706704731657104430907087823912930329563342149356932761966949392082107745926136084415459060686695704323643815157569545449816959755512795196592236689096703 rfl
  have hInt119 : (20365886614133232572020236205641848173192279115041078957931266715688428229795856700725974936028174007309974303985172939312655847415602540809974889048601467217479 : Int) * 1099511627776 ≤ (1146917411405 : Int) * 19524099049798663983987063286538075199822059873998288244212292538013876373235419597554994584957574747495086646043391029266841344000000000000000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2824130343093932326882632379450251286891730310656138887279530571064484291127673671418910169498514060799382322399575871697295894183040244487204803407763310903296 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) + ((q11EdgeS004G009082P03LogUp - q11EdgeS004G009082P03LogDown) / q11EdgeS004G009082P03LogDown)) + ((q11EdgeS004G009082P03LogK : Rat) * L2.hi))) = N3.frac (1146917411405) 1099511627776 := root129_rup_cert (1146917411405 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS004G009082P03LogPositive.lo = N3.frac (1146917410957) (1099511627776) := rfl
  have hBridge122 : q11EdgeS004G009082P03LogPositive.hi = N3.frac (1146917411405) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1146917410957 : Int) * 1099511627776 = (1146917410957 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) + ((q11EdgeS004G009082P03LogK : Rat) * L2.lo))) = q11EdgeS004G009082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1146917411405 : Int) * 1099511627776 = (1146917411405 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS004G009082P03LogY * q11EdgeS004G009082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS004G009082P03LogY) * q11EdgeS004G009082P03LogP6) / ((1 : Rat) - (q11EdgeS004G009082P03LogY ^ 2))))) + ((q11EdgeS004G009082P03LogUp - q11EdgeS004G009082P03LogDown) / q11EdgeS004G009082P03LogDown)) + ((q11EdgeS004G009082P03LogK : Rat) * L2.hi))) = q11EdgeS004G009082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS004G009082P03LogValue : QI := ⟨((1146917410957 : Rat) / 1099511627776), ((1146917411405 : Rat) / 1099511627776)⟩
theorem q11EdgeS004G009082P03LogValue_exact : logI q11EdgeS004G009082P03LogArgument = q11EdgeS004G009082P03LogValue := by
  refine q11LogI082_exact q11EdgeS004G009082P03LogArgument q11EdgeS004G009082P03LogK q11EdgeS004G009082P03LogPositive q11EdgeS004G009082P03LogValue q11EdgeS004G009082P03LogK_exact q11EdgeS004G009082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P03LogArgument = N3.frac (1305781476943385413410432350247906951121) (460098991207864727561820794304001562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (460098991207864727561820794304001562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 460098991207864727561820794304001562499 rfl
  have hInt7 : (0 : Int) * 460098991207864727561820794304001562500 < (1305781476943385413410432350247906951121 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1305781476943385413410432350247906951120 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS004G009082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P03LogPositive.lo = N3.frac (1146917410957) (1099511627776) := rfl
  have hBridge10 : q11EdgeS004G009082P03LogPositive.hi = N3.frac (1146917411405) (1099511627776) := rfl
  have hBridge11 : q11EdgeS004G009082P03LogValue.lo = N3.frac (1146917410957) (1099511627776) := rfl
  have hBridge12 : q11EdgeS004G009082P03LogValue.hi = N3.frac (1146917411405) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1146917410957 : Int) * 1099511627776 = (1146917410957 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS004G009082P03LogPositive.lo = q11EdgeS004G009082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1146917411405 : Int) * 1099511627776 = (1146917411405 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS004G009082P03LogPositive.hi = q11EdgeS004G009082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS004G009082P03AtanMagnitude : Rat := ((33305617153749395511 : Rat) / 14018464357812500000)
def q11EdgeS004G009082P03AtanReduced : Rat := ((14018464357812500000 : Rat) / 33305617153749395511)
def q11EdgeS004G009082P03AtanRatio : Rat := ((-5268688438124395511 : Rat) / 80629698665311291022)
def q11EdgeS004G009082P03AtanDown : Rat := ((-71846779745 : Rat) / 1099511627776)
def q11EdgeS004G009082P03AtanUp : Rat := ((-2245211867 : Rat) / 34359738368)
def q11EdgeS004G009082P03AtanIndex : Nat := 2
theorem q11EdgeS004G009082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS004G009082P03AtanArgument = q11EdgeS004G009082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS004G009082P03AtanArgument = N3.frac (33305617153749395511) (14018464357812500000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14018464357812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14018464357812499999 rfl
  have hInt5 : (0 : Int) * 14018464357812500000 ≤ (33305617153749395511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33305617153749395511 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS004G009082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS004G009082P03AtanMagnitude = N3.frac (33305617153749395511) (14018464357812500000) := rfl
  have hInt8 : (14018464357812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (14018464357812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33305617153749395511 : Int) * 14018464357812500000 = (33305617153749395511 : Int) * 14018464357812500000 := rfl
  have hBridge11 : q11EdgeS004G009082P03AtanArgument = q11EdgeS004G009082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS004G009082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS004G009082P03AtanMagnitude = q11EdgeS004G009082P03AtanReduced := by
  have hBridge1 : q11EdgeS004G009082P03AtanMagnitude = N3.frac (33305617153749395511) (14018464357812500000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (14018464357812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14018464357812499999 rfl
  have hInt5 : (1 : Int) * 14018464357812500000 < (33305617153749395511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19287152795936895510 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS004G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (14018464357812500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 14018464357812500000 * (33305617153749395511 : Int) = (14018464357812500000 : Int) * 1 * (33305617153749395511 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS004G009082P03AtanMagnitude) = N3.frac (14018464357812500000) (33305617153749395511) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS004G009082P03AtanReduced = N3.frac (14018464357812500000) (33305617153749395511) := rfl
  have hInt14 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (14018464357812500000 : Int) * 33305617153749395511 = (14018464357812500000 : Int) * 33305617153749395511 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS004G009082P03AtanMagnitude) = q11EdgeS004G009082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS004G009082P03AtanIndex_exact : atIdx q11EdgeS004G009082P03AtanReduced = q11EdgeS004G009082P03AtanIndex := by
  have hBridge1 : q11EdgeS004G009082P03AtanReduced = N3.frac (14018464357812500000) (33305617153749395511) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (33305617153749395511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33305617153749395510 rfl
  have hInt12 : (1 : Int) * 33305617153749395511 ≤ (14018464357812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 78842097708750604489 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt23 : 0 < (33305617153749395511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33305617153749395510 rfl
  have hInt24 : (3 : Int) * 33305617153749395511 ≤ (14018464357812500000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12230863401251813467 rfl
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS004G009082P03AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := rfl
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (33305617153749395511 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 33305617153749395510 rfl
  have hInt35 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt36 : (14018464357812500000 : Int) * 8 < (5 : Int) * 33305617153749395511 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 54380370906246977554 rfl
  have hBridge37 : q11EdgeS004G009082P03AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS004G009082P03AtanIndex]
theorem q11EdgeS004G009082P03AtanRatio_exact : (q11EdgeS004G009082P03AtanReduced - (q11EdgeS004G009082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS004G009082P03AtanReduced * ((q11EdgeS004G009082P03AtanIndex : Rat) / 4)) = q11EdgeS004G009082P03AtanRatio := by
  have hBridge1 : q11EdgeS004G009082P03AtanReduced = N3.frac (14018464357812500000) (33305617153749395511) := rfl
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS004G009082P03AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS004G009082P03AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS004G009082P03AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (66611234307498791022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((14018464357812500000 : Int) * 2 - (1 : Int) * 33305617153749395511) * (66611234307498791022 : Int) = (-5268688438124395511 : Int) * 33305617153749395511 * 2 := rfl
  have hBridge16 : (q11EdgeS004G009082P03AtanReduced - ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-5268688438124395511) (66611234307498791022) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (14018464357812500000 : Int) * (1 : Int) * (33305617153749395511 : Int) = (7009232178906250000 : Int) * 33305617153749395511 * 2 := rfl
  have hBridge22 : (q11EdgeS004G009082P03AtanReduced * ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (7009232178906250000) (33305617153749395511) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 33305617153749395511 + (7009232178906250000 : Int) * 1) * (33305617153749395511 : Int) = (40314849332655645511 : Int) * 1 * 33305617153749395511 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS004G009082P03AtanReduced * ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (40314849332655645511) (33305617153749395511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (66611234307498791022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (33305617153749395511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (80629698665311291022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (40314849332655645511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-5268688438124395511 : Int) * 33305617153749395511 * (80629698665311291022 : Int) = (-5268688438124395511 : Int) * 66611234307498791022 * (40314849332655645511 : Int) := rfl
  have hBridge33 : ((q11EdgeS004G009082P03AtanReduced - ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P03AtanReduced * ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-5268688438124395511) (80629698665311291022) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS004G009082P03AtanRatio = N3.frac (-5268688438124395511) (80629698665311291022) := rfl
  have hInt35 : (80629698665311291022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (80629698665311291022 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-5268688438124395511 : Int) * 80629698665311291022 = (-5268688438124395511 : Int) * 80629698665311291022 := rfl
  have hBridge38 : ((q11EdgeS004G009082P03AtanReduced - ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS004G009082P03AtanReduced * ((q11EdgeS004G009082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS004G009082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS004G009082P03AtanDown_exact : rdn q11EdgeS004G009082P03AtanRatio = q11EdgeS004G009082P03AtanDown := by
  have hBridge1 : q11EdgeS004G009082P03AtanRatio = N3.frac (-5268688438124395511) (80629698665311291022) := rfl
  have hInt2 : 0 < (80629698665311291022 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-71846779745 : Int) * 80629698665311291022 ≤ (-5268688438124395511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 65595633243592635854 rfl
  have hInt4 : (-5268688438124395511 : Int) * 1099511627776 < ((-71846779745 : Int)+1) * 80629698665311291022 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15034065421718655167 rfl
  have hBridge5 : (rdn q11EdgeS004G009082P03AtanRatio) = N3.frac (-71846779745) 1099511627776 := root129_rdn_cert (-71846779745 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71846779745 : Int) * 1099511627776 = (-71846779745 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS004G009082P03AtanRatio) = q11EdgeS004G009082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS004G009082P03AtanUp_exact : rup q11EdgeS004G009082P03AtanRatio = q11EdgeS004G009082P03AtanUp := by
  have hBridge1 : q11EdgeS004G009082P03AtanRatio = N3.frac (-5268688438124395511) (80629698665311291022) := rfl
  have hInt2 : 0 < (80629698665311291022 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-71846779744 : Int)-1) * 80629698665311291022 < (-5268688438124395511 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 65595633243592635853 rfl
  have hInt4 : (-5268688438124395511 : Int) * 1099511627776 ≤ (-71846779744 : Int) * 80629698665311291022 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 15034065421718655168 rfl
  have hBridge5 : (rup q11EdgeS004G009082P03AtanRatio) = N3.frac (-71846779744) 1099511627776 := root129_rup_cert (-71846779744 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS004G009082P03AtanUp = N3.frac (-2245211867) (34359738368) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-71846779744 : Int) * 34359738368 = (-2245211867 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS004G009082P03AtanRatio) = q11EdgeS004G009082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS004G009082P03AtanH0 : Rat := ((1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS004G009082P03AtanH1 : Rat := ((492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS004G009082P03AtanH2 : Rat := ((1220702989247307572131634738388987201517830398157638297999181470024747429893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS004G009082P03AtanH3 : Rat := ((144209827947591158058498436698599950181007616875199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS004G009082P03AtanH4 : Rat := ((13251726377923382041382711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS004G009082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS004G009082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS004G009082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS004G009082P03AtanP1 : Rat := ((5161959759726542265025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS004G009082P03AtanP2 : Rat := ((26645828561036101952071389920817657338250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS004G009082P03AtanP3 : Rat := ((137544694796640554259016867439513715180271593869146296658621890625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS004G009082P03AtanP4 : Rat := ((710000179704127263572224692677124689688333865054951545040038813640195096984735312890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS004G009082P03AtanP5 : Rat := ((3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS004G009082P03AtanP6 : Rat := ((18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS004G009082P03AtanH6_exact : hsum (-q11EdgeS004G009082P03AtanDown ^ 2) 6 0 = q11EdgeS004G009082P03AtanH6 := by
  have hBridge1 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge8 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (-5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS004G009082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS004G009082P03AtanH5_exact : hsum (-q11EdgeS004G009082P03AtanDown ^ 2) 5 1 = q11EdgeS004G009082P03AtanH5 := by
  have hBridge1 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge8 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (-5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-5161959759726542265025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH6)) = q11EdgeS004G009082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P03AtanDown ^ 2) 5 0 q11EdgeS004G009082P03AtanH6 q11EdgeS004G009082P03AtanH5 q11EdgeS004G009082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_42c64edc44f5a3ae : q11EdgeS004G009082P03AtanH4 = N3.frac (13251726377923382041382711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanH4_exact : hsum (-q11EdgeS004G009082P03AtanDown ^ 2) 4 2 = q11EdgeS004G009082P03AtanH4 := by
  have hBridge1 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge8 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (-5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P03AtanH4 = N3.frac (13251726377923382041382711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42c64edc44f5a3ae
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-5161959759726542265025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-5161959759726542265025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH5) = N3.frac (-5161959759726542265025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-5161959759726542265025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13251726377923382041382711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH5)) = N3.frac (13251726377923382041382711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13251726377923382041382711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13251726377923382041382711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH5)) = q11EdgeS004G009082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P03AtanDown ^ 2) 4 1 q11EdgeS004G009082P03AtanH5 q11EdgeS004G009082P03AtanH4 q11EdgeS004G009082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f4770843c8314e95 : q11EdgeS004G009082P03AtanH3 = N3.frac (144209827947591158058498436698599950181007616875199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanH3_exact : hsum (-q11EdgeS004G009082P03AtanDown ^ 2) 3 3 = q11EdgeS004G009082P03AtanH3 := by
  have hBridge1 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge8 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (-5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P03AtanH3 = N3.frac (144209827947591158058498436698599950181007616875199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4770843c8314e95
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P03AtanH4 = N3.frac (13251726377923382041382711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_42c64edc44f5a3ae
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-5161959759726542265025 : Int) * (13251726377923382041382711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-68404878309747263380908820044581252132814982775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH4) = N3.frac (-68404878309747263380908820044581252132814982775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-68404878309747263380908820044581252132814982775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144209827947591158058498436698599950181007616875199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH4)) = N3.frac (144209827947591158058498436698599950181007616875199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144209827947591158058498436698599950181007616875199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144209827947591158058498436698599950181007616875199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH4)) = q11EdgeS004G009082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P03AtanDown ^ 2) 3 2 q11EdgeS004G009082P03AtanH4 q11EdgeS004G009082P03AtanH3 q11EdgeS004G009082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_855e167026ab0707 : q11EdgeS004G009082P03AtanH2 = N3.frac (1220702989247307572131634738388987201517830398157638297999181470024747429893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanH2_exact : hsum (-q11EdgeS004G009082P03AtanDown ^ 2) 2 4 = q11EdgeS004G009082P03AtanH2 := by
  have hBridge1 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge8 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (-5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P03AtanH2 = N3.frac (1220702989247307572131634738388987201517830398157638297999181470024747429893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_855e167026ab0707
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P03AtanH3 = N3.frac (144209827947591158058498436698599950181007616875199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f4770843c8314e95
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5161959759726542265025 : Int) * (144209827947591158058498436698599950181007616875199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-744405328822553653918085925171065990123188475433127995818325494207614975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH3) = N3.frac (-744405328822553653918085925171065990123188475433127995818325494207614975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-744405328822553653918085925171065990123188475433127995818325494207614975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220702989247307572131634738388987201517830398157638297999181470024747429893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH3)) = N3.frac (1220702989247307572131634738388987201517830398157638297999181470024747429893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220702989247307572131634738388987201517830398157638297999181470024747429893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220702989247307572131634738388987201517830398157638297999181470024747429893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH3)) = q11EdgeS004G009082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P03AtanDown ^ 2) 2 3 q11EdgeS004G009082P03AtanH3 q11EdgeS004G009082P03AtanH2 q11EdgeS004G009082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fb67a45f68b61fdd : q11EdgeS004G009082P03AtanH1 = N3.frac (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanH1_exact : hsum (-q11EdgeS004G009082P03AtanDown ^ 2) 1 5 = q11EdgeS004G009082P03AtanH1 := by
  have hBridge1 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge8 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (-5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P03AtanH1 = N3.frac (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb67a45f68b61fdd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P03AtanH2 = N3.frac (1220702989247307572131634738388987201517830398157638297999181470024747429893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_855e167026ab0707
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5161959759726542265025 : Int) * (1220702989247307572131634738388987201517830398157638297999181470024747429893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1260243941814500740234003086757959178657234463436635449630054615847844439614825763261001522678465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH2) = N3.frac (-1260243941814500740234003086757959178657234463436635449630054615847844439614825763261001522678465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1260243941814500740234003086757959178657234463436635449630054615847844439614825763261001522678465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH2)) = N3.frac (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH2)) = q11EdgeS004G009082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P03AtanDown ^ 2) 1 4 q11EdgeS004G009082P03AtanH2 q11EdgeS004G009082P03AtanH1 q11EdgeS004G009082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_620a33a2aebca9a3 : q11EdgeS004G009082P03AtanH0 = N3.frac (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanH0_exact : hsum (-q11EdgeS004G009082P03AtanDown ^ 2) 0 6 = q11EdgeS004G009082P03AtanH0 := by
  have hBridge1 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge8 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (-5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS004G009082P03AtanH0 = N3.frac (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_620a33a2aebca9a3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS004G009082P03AtanH1 = N3.frac (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fb67a45f68b61fdd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-5161959759726542265025 : Int) * (492152761355915728293016011038408579294567510200950154408136556791084912215713141292043240559670591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-2540472749757537048017561713139995219267353866438194096158810486423209509070058140685315991726955180044211588853020379775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH1) = N3.frac (-2540472749757537048017561713139995219267353866438194096158810486423209509070058140685315991726955180044211588853020379775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-2540472749757537048017561713139995219267353866438194096158810486423209509070058140685315991726955180044211588853020379775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH1)) = N3.frac (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS004G009082P03AtanDown ^ 2)) * q11EdgeS004G009082P03AtanH1)) = q11EdgeS004G009082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS004G009082P03AtanDown ^ 2) 0 5 q11EdgeS004G009082P03AtanH1 q11EdgeS004G009082P03AtanH0 q11EdgeS004G009082P03AtanH1_exact hBridge33
theorem q11EdgeS004G009082P03AtanP0_exact : (q11EdgeS004G009082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS004G009082P03AtanP0 := by
  have hBridge1 : q11EdgeS004G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS004G009082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_af2b201ee81877a5 : q11EdgeS004G009082P03AtanP1 = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanP1_exact : (q11EdgeS004G009082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS004G009082P03AtanP1 := by
  have hBridge1 : q11EdgeS004G009082P03AtanP1 = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af2b201ee81877a5
  have hBridge2 : q11EdgeS004G009082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge10 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (5161959759726542265025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03AtanP0 * (q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5161959759726542265025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (5161959759726542265025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P03AtanP0 * (q11EdgeS004G009082P03AtanDown ^ 2)) = q11EdgeS004G009082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03AtanDown ^ 2) 0 q11EdgeS004G009082P03AtanP0 q11EdgeS004G009082P03AtanP1 q11EdgeS004G009082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c87f0f31da0f0187 : q11EdgeS004G009082P03AtanP2 = N3.frac (26645828561036101952071389920817657338250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanP2_exact : (q11EdgeS004G009082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS004G009082P03AtanP2 := by
  have hBridge1 : q11EdgeS004G009082P03AtanP2 = N3.frac (26645828561036101952071389920817657338250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c87f0f31da0f0187
  have hBridge2 : q11EdgeS004G009082P03AtanP1 = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_af2b201ee81877a5
  have hBridge3 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge10 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5161959759726542265025 : Int) * (5161959759726542265025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (26645828561036101952071389920817657338250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03AtanP1 * (q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (26645828561036101952071389920817657338250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26645828561036101952071389920817657338250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (26645828561036101952071389920817657338250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P03AtanP1 * (q11EdgeS004G009082P03AtanDown ^ 2)) = q11EdgeS004G009082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03AtanDown ^ 2) 1 q11EdgeS004G009082P03AtanP1 q11EdgeS004G009082P03AtanP2 q11EdgeS004G009082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_db8e1586ed0606e7 : q11EdgeS004G009082P03AtanP3 = N3.frac (137544694796640554259016867439513715180271593869146296658621890625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanP3_exact : (q11EdgeS004G009082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS004G009082P03AtanP3 := by
  have hBridge1 : q11EdgeS004G009082P03AtanP3 = N3.frac (137544694796640554259016867439513715180271593869146296658621890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db8e1586ed0606e7
  have hBridge2 : q11EdgeS004G009082P03AtanP2 = N3.frac (26645828561036101952071389920817657338250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c87f0f31da0f0187
  have hBridge3 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge10 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26645828561036101952071389920817657338250625 : Int) * (5161959759726542265025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (137544694796640554259016867439513715180271593869146296658621890625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03AtanP2 * (q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (137544694796640554259016867439513715180271593869146296658621890625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (137544694796640554259016867439513715180271593869146296658621890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (137544694796640554259016867439513715180271593869146296658621890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P03AtanP2 * (q11EdgeS004G009082P03AtanDown ^ 2)) = q11EdgeS004G009082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03AtanDown ^ 2) 2 q11EdgeS004G009082P03AtanP2 q11EdgeS004G009082P03AtanP3 q11EdgeS004G009082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_da4bfd9a00111a08 : q11EdgeS004G009082P03AtanP4 = N3.frac (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanP4_exact : (q11EdgeS004G009082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS004G009082P03AtanP4 := by
  have hBridge1 : q11EdgeS004G009082P03AtanP4 = N3.frac (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da4bfd9a00111a08
  have hBridge2 : q11EdgeS004G009082P03AtanP3 = N3.frac (137544694796640554259016867439513715180271593869146296658621890625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_db8e1586ed0606e7
  have hBridge3 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge10 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (137544694796640554259016867439513715180271593869146296658621890625 : Int) * (5161959759726542265025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03AtanP3 * (q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P03AtanP3 * (q11EdgeS004G009082P03AtanDown ^ 2)) = q11EdgeS004G009082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03AtanDown ^ 2) 3 q11EdgeS004G009082P03AtanP3 q11EdgeS004G009082P03AtanP4 q11EdgeS004G009082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_95f3acff9ec85e03 : q11EdgeS004G009082P03AtanP5 = N3.frac (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanP5_exact : (q11EdgeS004G009082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS004G009082P03AtanP5 := by
  have hBridge1 : q11EdgeS004G009082P03AtanP5 = N3.frac (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95f3acff9ec85e03
  have hBridge2 : q11EdgeS004G009082P03AtanP4 = N3.frac (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_da4bfd9a00111a08
  have hBridge3 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge10 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (710000179704127263572224692677124689688333865054951545040038813640195096984735312890625 : Int) * (5161959759726542265025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03AtanP4 * (q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P03AtanP4 * (q11EdgeS004G009082P03AtanDown ^ 2)) = q11EdgeS004G009082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03AtanDown ^ 2) 4 q11EdgeS004G009082P03AtanP4 q11EdgeS004G009082P03AtanP5 q11EdgeS004G009082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7f07de4daac953bd : q11EdgeS004G009082P03AtanP6 = N3.frac (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanP6_exact : (q11EdgeS004G009082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS004G009082P03AtanP6 := by
  have hBridge1 : q11EdgeS004G009082P03AtanP6 = N3.frac (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f07de4daac953bd
  have hBridge2 : q11EdgeS004G009082P03AtanP5 = N3.frac (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_95f3acff9ec85e03
  have hBridge3 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-71846779745 : Int) * (-71846779745 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (5161959759726542265025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS004G009082P03AtanDown ^ 2) = (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanDown) := pow_two q11EdgeS004G009082P03AtanDown
  have hBridge10 : (q11EdgeS004G009082P03AtanDown ^ 2) = N3.frac (5161959759726542265025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3664992357031318599505004110122078928892414366221108546826993591433800499520367133553869360437031767587890625 : Int) * (5161959759726542265025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS004G009082P03AtanP5 * (q11EdgeS004G009082P03AtanDown ^ 2)) = N3.frac (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS004G009082P03AtanP5 * (q11EdgeS004G009082P03AtanDown ^ 2)) = q11EdgeS004G009082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS004G009082P03AtanDown ^ 2) 5 q11EdgeS004G009082P03AtanP5 q11EdgeS004G009082P03AtanP6 q11EdgeS004G009082P03AtanP5_exact hBridge19
def q11EdgeS004G009082P03AtanSeries : QI := ⟨((-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785 : Rat) / (693 * 2 ^ 520)), ((-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567 : Rat) / (693 * 2 ^ 520))⟩
def q11EdgeS004G009082P03AtanShifted : QI := ⟨((451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651 : Rat) / (330448150634765625 * 2 ^ 520)), ((90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137 : Rat) / (66089630126953125 * 2 ^ 520))⟩
def q11EdgeS004G009082P03AtanPositive : QI := ⟨((265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127 : Rat) / (66089630126953125 * 2 ^ 520)), ((1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589 : Rat) / (330448150634765625 * 2 ^ 520))⟩
def q11EdgeS004G009082P03AtanValue : QI := ⟨((1289067670943 : Rat) / 1099511627776), ((1289067670945 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_18624e3a8d35c83a : q11EdgeS004G009082P03AtanSeries.lo = N3.frac (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7a98c1fdf4e645f3 : q11EdgeS004G009082P03AtanSeries.hi = N3.frac (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567) (((693 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanSeries_exact : atser q11EdgeS004G009082P03AtanRatio = q11EdgeS004G009082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS004G009082P03AtanRatio q11EdgeS004G009082P03AtanDown q11EdgeS004G009082P03AtanUp q11EdgeS004G009082P03AtanH0 q11EdgeS004G009082P03AtanP6 q11EdgeS004G009082P03AtanSeries
    q11EdgeS004G009082P03AtanDown_exact q11EdgeS004G009082P03AtanUp_exact q11EdgeS004G009082P03AtanH0_exact q11EdgeS004G009082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P03AtanDown = N3.frac (-71846779745) (1099511627776) := rfl
  have hBridge5 : q11EdgeS004G009082P03AtanUp = N3.frac (-2245211867) (34359738368) := rfl
  have hBridge6 : q11EdgeS004G009082P03AtanH0 = N3.frac (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_620a33a2aebca9a3
  have hBridge7 : q11EdgeS004G009082P03AtanP6 = N3.frac (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7f07de4daac953bd
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-71846779745 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 71846779744 rfl
  have hBridge11 : q11EdgeS004G009082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-71846779745 : Int) * (1786958692764470115583534424484947233691218760564213700295488123596245592548600889737658913831408562005036686588260992529793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-128387227612462009555964889944595338966960037630868953654241376633282794396766341332892610813981145017483046401951383032863128021442785 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanH0) = N3.frac (-128387227612462009555964889944595338966960037630868953654241376633282794396766341332892610813981145017483046401951383032863128021442785) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS004G009082P03AtanDown) = N3.frac (71846779745) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-71846779745) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (71846779745 : Int) * (18918543066700999161729916235726552538354495153046171863267042107510235491689706796576756260650819560678201086254544810449462890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1359236396809563530544238924965545120271326077991578375675563430415928499704512142097279727045529243329784376266950028001595334756285400390625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS004G009082P03AtanDown) * q11EdgeS004G009082P03AtanP6) = N3.frac (1359236396809563530544238924965545120271326077991578375675563430415928499704512142097279727045529243329784376266950028001595334756285400390625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1359236396809563530544238924965545120271326077991578375675563430415928499704512142097279727045529243329784376266950028001595334756285400390625 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (104556645908427963888018378843503470790102005999352182744274110031994499977270164776713825157348403333060336635919232923199641135098876953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS004G009082P03AtanDown) * q11EdgeS004G009082P03AtanP6) / (13 : Rat)) = N3.frac (104556645908427963888018378843503470790102005999352182744274110031994499977270164776713825157348403333060336635919232923199641135098876953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt32 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt33 : ((-128387227612462009555964889944595338966960037630868953654241376633282794396766341332892610813981145017483046401951383032863128021442785 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (104556645908427963888018378843503470790102005999352182744274110031994499977270164776713825157348403333060336635919232923199641135098876953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanH0) - (((-q11EdgeS004G009082P03AtanDown) * q11EdgeS004G009082P03AtanP6) / (13 : Rat))) = N3.frac (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt37 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt38 : ((-128387227612462009555964889944595338966960037630868953654241376633282794396766341332892610813981145017483046401951383032863128021442785 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (104556645908427963888018378843503470790102005999352182744274110031994499977270164776713825157348403333060336635919232923199641135098876953125 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-155210634369445512801336562257156589527318839960291031247838514939783396225236171189193702179484934400535098295494338553274630583786851735905393902958241624535 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanH0) + (((-q11EdgeS004G009082P03AtanDown) * q11EdgeS004G009082P03AtanP6) / (13 : Rat))) = N3.frac (-155210634369445512801336562257156589527318839960291031247838514939783396225236171189193702179484934400535098295494338553274630583786851735905393902958241624535) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-2245211867 : Int) * 1099511627776 - (-71846779745 : Int) * 34359738368) * (1099511627776 : Int) = (1 : Int) * 34359738368 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS004G009082P03AtanUp - q11EdgeS004G009082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt48 : ((-155210634369445512801336562257156589527318839960291031247838514939783396225236171189193702179484934400535098295494338553274630583786851735905393902958241624535 : Int) * 1099511627776 + (1 : Int) * ((693 * 2 ^ 520 : Nat) : Int)) * (((693 * 2 ^ 520 : Nat) : Int) : Int) = (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567 : Int) * ((693 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanH0) + (((-q11EdgeS004G009082P03AtanDown) * q11EdgeS004G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P03AtanUp - q11EdgeS004G009082P03AtanDown)) = N3.frac (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567) (((693 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS004G009082P03AtanSeries.lo = N3.frac (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18624e3a8d35c83a
  have hBridge53 : q11EdgeS004G009082P03AtanSeries.hi = N3.frac (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a98c1fdf4e645f3
  have hInt54 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt55 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt56 : (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanH0) - (((-q11EdgeS004G009082P03AtanDown) * q11EdgeS004G009082P03AtanP6) / (13 : Rat))) = q11EdgeS004G009082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt59 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt60 : (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567 : Int) * ((693 * 2 ^ 520 : Nat) : Int) = (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567 : Int) * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS004G009082P03AtanDown * q11EdgeS004G009082P03AtanH0) + (((-q11EdgeS004G009082P03AtanDown) * q11EdgeS004G009082P03AtanP6) / (13 : Rat))) + (q11EdgeS004G009082P03AtanUp - q11EdgeS004G009082P03AtanDown)) = q11EdgeS004G009082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_ac694264612ba61e : q11EdgeS004G009082P03AtanShifted.lo = N3.frac (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9c95c17e4b413b60 : q11EdgeS004G009082P03AtanShifted.hi = N3.frac (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanShifted_exact : atanS q11EdgeS004G009082P03AtanReduced = q11EdgeS004G009082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS004G009082P03AtanReduced q11EdgeS004G009082P03AtanRatio q11EdgeS004G009082P03AtanIndex q11EdgeS004G009082P03AtanSeries q11EdgeS004G009082P03AtanShifted
    q11EdgeS004G009082P03AtanIndex_exact q11EdgeS004G009082P03AtanRatio_exact q11EdgeS004G009082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS004G009082P03AtanSeries.lo = N3.frac (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_18624e3a8d35c83a
  have hBridge9 : q11EdgeS004G009082P03AtanSeries.hi = N3.frac (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567) (((693 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_7a98c1fdf4e645f3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt12 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt13 : ((463647609000806116214 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-155210634369445657716847791338314538320791917056101546329218830041908679789152675533570670675933314925896766380381358174901207967843683290608007150001698655785 : Int) * 1000000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS004G009082P03AtanSeries.lo) = N3.frac (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((693 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt17 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt18 : ((463647609000806116215 : Int) * ((693 * 2 ^ 520 : Nat) : Int) + (-155210634367282141055967579640809142647072175710407252734971689932238000452215788574191604604741562271112098359480578490007495794120306288759647121240982532567 : Int) * 1000000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137 : Int) * 1000000000000000000000 * ((693 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS004G009082P03AtanSeries.hi) = N3.frac (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS004G009082P03AtanShifted.lo = N3.frac (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac694264612ba61e
  have hBridge21 : q11EdgeS004G009082P03AtanShifted.hi = N3.frac (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c95c17e4b413b60
  have hInt22 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt23 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt24 : (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS004G009082P03AtanSeries.lo) = q11EdgeS004G009082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt27 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt28 : (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS004G009082P03AtanSeries.hi) = q11EdgeS004G009082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS004G009082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_65189c6aaa452fd4 : q11EdgeS004G009082P03AtanPositive.lo = N3.frac (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3dd61bc96d608c68 : q11EdgeS004G009082P03AtanPositive.hi = N3.frac (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS004G009082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS004G009082P03AtanPositive_exact : atanP q11EdgeS004G009082P03AtanMagnitude = q11EdgeS004G009082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS004G009082P03AtanMagnitude q11EdgeS004G009082P03AtanReduced q11EdgeS004G009082P03AtanShifted q11EdgeS004G009082P03AtanPositive
    q11EdgeS004G009082P03AtanReduced_exact q11EdgeS004G009082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P03AtanMagnitude = N3.frac (33305617153749395511) (14018464357812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14018464357812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14018464357812499999 rfl
  have hInt7 : (1 : Int) * 14018464357812500000 < (33305617153749395511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19287152795936895510 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS004G009082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS004G009082P03AtanShifted.lo = N3.frac (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ac694264612ba61e
  have hBridge24 : q11EdgeS004G009082P03AtanShifted.hi = N3.frac (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_9c95c17e4b413b60
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt32 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt33 : ((157079632679489661923 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) - (90374551634378360323892261692156112159403895912662237117655625611349067566147853224570766922050788859076290732484697134302145243374573971845245166315795058172460789971762137 : Int) * 100000000000000000000) * (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) = (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127 : Int) * 100000000000000000000 * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P03AtanShifted.hi) = N3.frac (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt42 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt43 : ((314159265358979323847 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) - (451872758170860156482027844369126426075282109085360137526892496761936790495452139320415643776094550757457099616369611804383619862340377641610038355610319733087256218076435651 : Int) * 200000000000000000000) * (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) = (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589 : Int) * 200000000000000000000 * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P03AtanShifted.lo) = N3.frac (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS004G009082P03AtanPositive.lo = N3.frac (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65189c6aaa452fd4
  have hBridge46 : q11EdgeS004G009082P03AtanPositive.hi = N3.frac (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dd61bc96d608c68
  have hInt47 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt48 : (((66089630126953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt49 : (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) = (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS004G009082P03AtanShifted.hi) = q11EdgeS004G009082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt52 : (((330448150634765625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt53 : (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) = (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS004G009082P03AtanShifted.lo) = q11EdgeS004G009082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS004G009082P03AtanValue_exact : atanI q11EdgeS004G009082P03AtanArgument = q11EdgeS004G009082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS004G009082P03AtanArgument q11EdgeS004G009082P03AtanMagnitude q11EdgeS004G009082P03AtanPositive q11EdgeS004G009082P03AtanValue
    q11EdgeS004G009082P03AtanMagnitude_exact q11EdgeS004G009082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P03AtanArgument = N3.frac (33305617153749395511) (14018464357812500000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (14018464357812500000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 14018464357812499999 rfl
  have hInt7 : (0 : Int) * 14018464357812500000 ≤ (33305617153749395511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33305617153749395511 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS004G009082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS004G009082P03AtanPositive.lo = N3.frac (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127) (((66089630126953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65189c6aaa452fd4
  have hBridge10 : q11EdgeS004G009082P03AtanPositive.hi = N3.frac (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589) (((330448150634765625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3dd61bc96d608c68
  have hInt11 : 0 < ((66089630126953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 66089630126953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 66089630126953124)
  have hInt12 : (1289067670943 : Int) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) ≤ (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27130042604859523806751731762449439427982755931203924882907604061384630406803337750535427239819840573362899577412143045182505730910050623892420964676550374929320960487063552 rfl
  have hInt13 : (265954263418860053983384178736542325639510455070905863772925640952845042498232172200177016888716708856103352744405350472009073456005919803648659017970588697881153359753561127 : Int) * 1099511627776 < ((1289067670943 : Int)+1) * ((66089630126953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 199715926522343107785162314227703181820630537859580465028284487747677441684040608902875190158365317517193547632627769875756250147719807114703245997267206425070679039512936447 rfl
  have hBridge14 : (rdn q11EdgeS004G009082P03AtanPositive.lo) = N3.frac (1289067670943) 1099511627776 := root129_rdn_cert (1289067670943 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((330448150634765625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 330448150634765625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 330448150634765624)
  have hInt16 : ((1289067670945 : Int)-1) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) < (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 135726197970442314620141539735147487531542138314822515837346433638756050106737011991424290994545908884051514882164177323972583575393935288880224066141714323461545326295384063 rfl
  have hInt17 : (1329771317095331915060025507002545828709087496982234182457229168403803369574227790098549827080014036484776383203035255179436384814813089058882951462787345490645706204598774589 : Int) * 1099511627776 ≤ (1289067670945 : Int) * ((330448150634765625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 998503647665570843339428690215615618711524330639099433718614025406554310347482721275628795996379881568730721168035387280721195817755353404098110743577069676538454673704615936 rfl
  have hBridge18 : (rup q11EdgeS004G009082P03AtanPositive.hi) = N3.frac (1289067670945) 1099511627776 := root129_rup_cert (1289067670945 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS004G009082P03AtanValue.lo = N3.frac (1289067670943) (1099511627776) := rfl
  have hBridge20 : q11EdgeS004G009082P03AtanValue.hi = N3.frac (1289067670945) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1289067670943 : Int) * 1099511627776 = (1289067670943 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS004G009082P03AtanPositive.lo) = q11EdgeS004G009082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1289067670945 : Int) * 1099511627776 = (1289067670945 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS004G009082P03AtanPositive.hi) = q11EdgeS004G009082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS004G009082P03 : EV := ⟨⟨((12825968889 : Rat) / 549755813888), ((1603246133 : Rat) / 68719476736)⟩, ⟨((1146917410957 : Rat) / 2199023255552), ((1146917411405 : Rat) / 2199023255552)⟩, ⟨((1289067670943 : Rat) / 1099511627776), ((1289067670945 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS004G009082P03AtU_exact : edge q11EdgeS004G009082P03U q11EdgeS004G009082Y = q11EdgeS004G009082P03 := by
  refine q11Edge082_exact q11EdgeS004G009082P03U q11EdgeS004G009082Y q11EdgeS004G009082P03LogArgument q11EdgeS004G009082P03AtanArgument q11EdgeS004G009082P03LogValue q11EdgeS004G009082P03AtanValue q11EdgeS004G009082P03
    q11EdgeS004G009082P03LogArgument_exact q11EdgeS004G009082P03AtanArgument_exact q11EdgeS004G009082P03LogValue_exact q11EdgeS004G009082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS004G009082P03U = N3.frac (33305617153749395511) (21449918209817601250) := rfl
  have hBridge5 : q11EdgeS004G009082Y = N3.frac (11214771486250000) (17159934567854081) := rfl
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
  have hInt17 : 0 < (21449918209817601250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21449918209817601249 rfl
  have hInt18 : (0 : Int) * 21449918209817601250 ≤ (33305617153749395511 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 33305617153749395511 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS004G009082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (17159934567854081 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 17159934567854080 rfl
  have hInt22 : (0 : Int) * 17159934567854081 ≤ (11214771486250000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11214771486250000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS004G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS004G009082P03LogValue.lo = N3.frac (1146917410957) (1099511627776) := rfl
  have hBridge25 : q11EdgeS004G009082P03LogValue.hi = N3.frac (1146917411405) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1146917410957 : Int) * (2199023255552 : Int) = (1146917410957 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.lo) = N3.frac (1146917410957) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1146917411405 : Int) * (2199023255552 : Int) = (1146917411405 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.hi) = N3.frac (1146917411405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS004G009082P03AtanValue.lo = N3.frac (1289067670943) (1099511627776) := rfl
  have hBridge37 : q11EdgeS004G009082P03AtanValue.hi = N3.frac (1289067670945) (1099511627776) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1146917410957 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1052105844595 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.lo) - (1 : Rat)) = N3.frac (-1052105844595) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (9433773794615445861777276928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (33305617153749395511 : Int) * (-1052105844595 : Int) * (9433773794615445861777276928000 : Int) = (-7008206893060645547014271322609 : Int) * 21449918209817601250 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.lo) - (1 : Rat))) = N3.frac (-7008206893060645547014271322609) (9433773794615445861777276928000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (11214771486250000 : Int) * (1289067670943 : Int) * (1179221724326930732722159616 : Int) = (903537459996140878064609375 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge52 : (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.lo) = N3.frac (903537459996140878064609375) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (9433773794615445861777276928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (9433773794615445861777276928000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-7008206893060645547014271322609 : Int) * 1179221724326930732722159616 + (903537459996140878064609375 : Int) * 9433773794615445861777276928000) * (9433773794615445861777276928000 : Int) = (220092786908481477502603677391 : Int) * 9433773794615445861777276928000 * 1179221724326930732722159616 := rfl
  have hBridge57 : ((q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.lo)) = N3.frac (220092786908481477502603677391) (9433773794615445861777276928000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1146917411405 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1052105844147 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1052105844147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21449918209817601250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (33305617153749395511 : Int) * (-1052105844147 : Int) * (47168868973077229308886384640000 : Int) = (-35041034450382311250191627424117 : Int) * 21449918209817601250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.hi) - (1 : Rat))) = N3.frac (-35041034450382311250191627424117) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (17159934567854081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (11214771486250000 : Int) * (1289067670945 : Int) * (1179221724326930732722159616 : Int) = (903537459997542724500390625 : Int) * 17159934567854081 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.hi) = N3.frac (903537459997542724500390625) (1179221724326930732722159616) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1179221724326930732722159616 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (47168868973077229308886384640000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-35041034450382311250191627424117 : Int) * 1179221724326930732722159616 + (903537459997542724500390625 : Int) * 47168868973077229308886384640000) * (47168868973077229308886384640000 : Int) = (1100463949519397729823997575883 : Int) * 47168868973077229308886384640000 * 1179221724326930732722159616 := rfl
  have hBridge77 : ((q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.hi)) = N3.frac (1100463949519397729823997575883) (47168868973077229308886384640000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (9433773794615445861777276928000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (25651937778 : Int) * 9433773794615445861777276928000 ≤ (220092786908481477502603677391 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4298403385194996355050992828416 rfl
  have hInt80 : (220092786908481477502603677391 : Int) * 1099511627776 < ((25651937778 : Int)+1) * 9433773794615445861777276928000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5135370409420449506726284099583 rfl
  have hBridge81 : (rdn ((q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.lo))) = N3.frac (25651937778) 1099511627776 := root129_rdn_cert (25651937778 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (47168868973077229308886384640000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((25651938128 : Int)-1) * 47168868973077229308886384640000 < (1100463949519397729823997575883 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26931775781798126588592241246207 rfl
  have hInt84 : (1100463949519397729823997575883 : Int) * 1099511627776 ≤ (25651938128 : Int) * 47168868973077229308886384640000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 20237093191279102720294143393792 rfl
  have hBridge85 : (rup ((q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.hi))) = N3.frac (25651938128) 1099511627776 := root129_rup_cert (25651938128 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS004G009082P03.g.lo = N3.frac (12825968889) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (25651937778 : Int) * 549755813888 = (12825968889 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.lo))) = q11EdgeS004G009082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS004G009082P03.g.hi = N3.frac (1603246133) (68719476736) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (25651938128 : Int) * 68719476736 = (1603246133 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS004G009082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS004G009082Y * q11EdgeS004G009082P03AtanValue.hi))) = q11EdgeS004G009082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS004G009082P03.l.lo = N3.frac (1146917410957) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1146917410957 : Int) * 2199023255552 = (1146917410957 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.lo) = q11EdgeS004G009082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS004G009082P03.l.hi = N3.frac (1146917411405) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1146917411405 : Int) * 2199023255552 = (1146917411405 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS004G009082P03LogValue.hi) = q11EdgeS004G009082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS004G009082P03.a.lo = N3.frac (1289067670943) (1099511627776) := rfl
  have hInt107 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (1289067670943 : Int) * 1099511627776 = (1289067670943 : Int) * 1099511627776 := rfl
  have hBridge110 : q11EdgeS004G009082P03AtanValue.lo = q11EdgeS004G009082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS004G009082P03.a.hi = N3.frac (1289067670945) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1289067670945 : Int) * 1099511627776 = (1289067670945 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS004G009082P03AtanValue.hi = q11EdgeS004G009082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS004G009082P03_exact : edge (q11EdgeS004G009082X - pinnedEdge 3) q11EdgeS004G009082Y = q11EdgeS004G009082P03 := by
  rw [q11EdgeS004G009082P03U_exact]
  exact q11EdgeS004G009082P03AtU_exact

end Li2Lean.P0.Q11Data
end
