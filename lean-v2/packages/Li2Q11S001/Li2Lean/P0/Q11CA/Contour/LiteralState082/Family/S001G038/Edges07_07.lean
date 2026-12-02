/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G038.Coordinates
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
def q11EdgeS001G038082P07U : Rat := ((199494700999628607227 : Rat) / 156817792503428005625)
def q11EdgeS001G038082P07LogArgument : Rat := ((40263379581185407391166011811591836629529 : Rat) / 24591820045648200799591916847565031640625)
def q11EdgeS001G038082P07AtanArgument : Rat := ((199494700999628607227 : Rat) / 21569512146875000000)
theorem q11EdgeS001G038082P07U_exact : q11EdgeS001G038082X - pinnedEdge 7 = q11EdgeS001G038082P07U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (36 : Int) * 1254542340027424045000) * (156817792503428005625 : Int) = (199494700999628607227 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 7) = N3.frac (199494700999628607227) (156817792503428005625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P07U = N3.frac (199494700999628607227) (156817792503428005625) := rfl
  have hInt9 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (199494700999628607227 : Int) * 156817792503428005625 = (199494700999628607227 : Int) * 156817792503428005625 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 7) = q11EdgeS001G038082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P07LogArgument_exact : q11EdgeS001G038082P07U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P07LogArgument := by
  have hBridge1 : q11EdgeS001G038082P07U = N3.frac (199494700999628607227) (156817792503428005625) := rfl
  have hInt2 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (199494700999628607227 : Int) * (199494700999628607227 : Int) * (24591820045648200799591916847565031640625 : Int) = (39798135726931219219593746186591836629529 : Int) * 156817792503428005625 * 156817792503428005625 := rfl
  have hBridge6 : (q11EdgeS001G038082P07U * q11EdgeS001G038082P07U) = N3.frac (39798135726931219219593746186591836629529) (24591820045648200799591916847565031640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07U ^ 2) = (q11EdgeS001G038082P07U * q11EdgeS001G038082P07U) := pow_two q11EdgeS001G038082P07U
  have hBridge8 : (q11EdgeS001G038082P07U ^ 2) = N3.frac (39798135726931219219593746186591836629529) (24591820045648200799591916847565031640625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((39798135726931219219593746186591836629529 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 24591820045648200799591916847565031640625) * (24591820045648200799591916847565031640625 : Int) = (40263379581185407391166011811591836629529 : Int) * 24591820045648200799591916847565031640625 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P07U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (40263379581185407391166011811591836629529) (24591820045648200799591916847565031640625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P07LogArgument = N3.frac (40263379581185407391166011811591836629529) (24591820045648200799591916847565031640625) := rfl
  have hInt23 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (40263379581185407391166011811591836629529 : Int) * 24591820045648200799591916847565031640625 = (40263379581185407391166011811591836629529 : Int) * 24591820045648200799591916847565031640625 := rfl
  have hBridge26 : ((q11EdgeS001G038082P07U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P07AtanArgument_exact : q11EdgeS001G038082P07U / q11EdgeS001G038082Y = q11EdgeS001G038082P07AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P07U = N3.frac (199494700999628607227) (156817792503428005625) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21569512146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (199494700999628607227 : Int) * 250908468005484809 * (21569512146875000000 : Int) = (199494700999628607227 : Int) * 156817792503428005625 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P07U / q11EdgeS001G038082Y) = N3.frac (199494700999628607227) (21569512146875000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P07AtanArgument = N3.frac (199494700999628607227) (21569512146875000000) := rfl
  have hInt10 : (21569512146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (21569512146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (199494700999628607227 : Int) * 21569512146875000000 = (199494700999628607227 : Int) * 21569512146875000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P07U / q11EdgeS001G038082Y) = q11EdgeS001G038082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P07LogK : Int := 1
def q11EdgeS001G038082P07LogDown : Rat := ((450048572461 : Rat) / 549755813888)
def q11EdgeS001G038082P07LogUp : Rat := ((900097144923 : Rat) / 1099511627776)
def q11EdgeS001G038082P07LogY : Rat := ((-99707241427 : Rat) / 999804386349)
theorem q11EdgeS001G038082P07LogK_exact : logRed q11EdgeS001G038082P07LogArgument = q11EdgeS001G038082P07LogK := by
  have hBridge1 : q11EdgeS001G038082P07LogArgument = N3.frac (40263379581185407391166011811591836629529) (24591820045648200799591916847565031640625) := rfl
  have hInt2 : (24591820045648200799591916847565031640625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-6546040134513307472855945801490981468681 : Int) * 40263379581185407391166011811591836629529 + (10717616597728161931611269129803498832002 : Int) * 24591820045648200799591916847565031640625 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P07LogArgument.num = (40263379581185407391166011811591836629529 : Int) ∧ q11EdgeS001G038082P07LogArgument.den = (24591820045648200799591916847565031640625 : Nat) := N3.canonical hInt2 (-6546040134513307472855945801490981468681) (10717616597728161931611269129803498832002) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 134 ≤ 40263379581185407391166011811591836629529 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (40263379581185407391166011811591836629529 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 40263379581185407391166011811591836629529 = 134 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 24591820045648200799591916847565031640625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (24591820045648200799591916847565031640625 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 24591820045648200799591916847565031640625 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (40263379581185407391166011811591836629529 : Int) * 1 * (24591820045648200799591916847565031640625 : Int) = (40263379581185407391166011811591836629529 : Int) * 24591820045648200799591916847565031640625 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P07LogArgument / pow2z (0 : Int)) = N3.frac (40263379581185407391166011811591836629529) (24591820045648200799591916847565031640625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (24591820045648200799591916847565031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24591820045648200799591916847565031640624 rfl
  have hInt41 : (4 : Int) * 24591820045648200799591916847565031640625 < (40263379581185407391166011811591836629529 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 22422858560963418975130368044515383326086 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (134 : Int) - 134 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 40263379581185407391166011811591836629529 : Int) - (Nat.log2 24591820045648200799591916847565031640625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G038082P07LogArgument (0) he hBridge42
theorem q11EdgeS001G038082P07LogDown_exact : rdn (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK) = q11EdgeS001G038082P07LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogArgument = N3.frac (40263379581185407391166011811591836629529) (24591820045648200799591916847565031640625) := rfl
  have hInt10 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49183640091296401599183833695130063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40263379581185407391166011811591836629529 : Int) * 1 * (49183640091296401599183833695130063281250 : Int) = (40263379581185407391166011811591836629529 : Int) * 24591820045648200799591916847565031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK) = N3.frac (40263379581185407391166011811591836629529) (49183640091296401599183833695130063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49183640091296401599183833695130063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (900097144922 : Int) * 49183640091296401599183833695130063281250 ≤ (40263379581185407391166011811591836629529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25021923240959495204351583344580162885004 rfl
  have hInt18 : (40263379581185407391166011811591836629529 : Int) * 1099511627776 < ((900097144922 : Int)+1) * 49183640091296401599183833695130063281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24161716850336906394832250350549900396245 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK)) = N3.frac (900097144922) 1099511627776 := root129_rdn_cert (900097144922 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P07LogDown = N3.frac (450048572461) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900097144922 : Int) * 549755813888 = (450048572461 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK)) = q11EdgeS001G038082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P07LogUp_exact : rup (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK) = q11EdgeS001G038082P07LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P07LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P07LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P07LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogArgument = N3.frac (40263379581185407391166011811591836629529) (24591820045648200799591916847565031640625) := rfl
  have hInt10 : (24591820045648200799591916847565031640625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (49183640091296401599183833695130063281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40263379581185407391166011811591836629529 : Int) * 1 * (49183640091296401599183833695130063281250 : Int) = (40263379581185407391166011811591836629529 : Int) * 24591820045648200799591916847565031640625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK) = N3.frac (40263379581185407391166011811591836629529) (49183640091296401599183833695130063281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (49183640091296401599183833695130063281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((900097144923 : Int)-1) * 49183640091296401599183833695130063281250 < (40263379581185407391166011811591836629529 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25021923240959495204351583344580162885003 rfl
  have hInt18 : (40263379581185407391166011811591836629529 : Int) * 1099511627776 ≤ (900097144923 : Int) * 49183640091296401599183833695130063281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24161716850336906394832250350549900396246 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK)) = N3.frac (900097144923) 1099511627776 := root129_rup_cert (900097144923 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P07LogUp = N3.frac (900097144923) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (900097144923 : Int) * 1099511627776 = (900097144923 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P07LogArgument / pow2z q11EdgeS001G038082P07LogK)) = q11EdgeS001G038082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P07LogY_exact : logCoordinate q11EdgeS001G038082P07LogDown = q11EdgeS001G038082P07LogY := by
  have hBridge1 : q11EdgeS001G038082P07LogDown = N3.frac (450048572461) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((450048572461 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-99707241427 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P07LogDown - (1 : Rat)) = N3.frac (-99707241427) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((450048572461 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (999804386349 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P07LogDown + (1 : Rat)) = N3.frac (999804386349) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-99707241427 : Int) * 549755813888 * (999804386349 : Int) = (-99707241427 : Int) * 549755813888 * (999804386349 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P07LogDown - (1 : Rat)) / (q11EdgeS001G038082P07LogDown + (1 : Rat))) = N3.frac (-99707241427) (999804386349) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P07LogDown = ((q11EdgeS001G038082P07LogDown - (1 : Rat)) / (q11EdgeS001G038082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P07LogDown = N3.frac (-99707241427) (999804386349) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt23 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-99707241427 : Int) * 999804386349 = (-99707241427 : Int) * 999804386349 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P07LogDown = q11EdgeS001G038082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P07LogH0 : Rat := ((385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372 : Rat) / 384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385)
def q11EdgeS001G038082P07LogH1 : Rat := ((128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003 : Rat) / 384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385)
def q11EdgeS001G038082P07LogH2 : Rat := ((77460287977493761141350288664568509202159221962407950079927212228849561952 : Rat) / 384548353387208344611062837130299048518470177653856808235886306834836219385)
def q11EdgeS001G038082P07LogH3 : Rat := ((11077109436849170146569171049153593271212917024935 : Rat) / 76939768671478314020066059539836647185970425749277)
def q11EdgeS001G038082P07LogH4 : Rat := ((1231685636280727068668308 : Rat) / 10995696920589705033047811)
def q11EdgeS001G038082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P07LogP1 : Rat := ((9941533992982064996329 : Rat) / 999608810962700457549801)
def q11EdgeS001G038082P07LogP2 : Rat := ((98834098133617921151680669087750678783476241 : Rat) / 999217774954263818442416357660216197220395139601)
def q11EdgeS001G038082P07LogP3 : Rat := ((982562546261087829290580669152490891686844391964245924803523719289 : Rat) / 998826891914826869119643732805971554593429032867160540872431965804769401)
def q11EdgeS001G038082P07LogP4 : Rat := ((9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081 : Rat) / 998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201)
def q11EdgeS001G038082P07LogP5 : Rat := ((97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649 : Rat) / 998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001)
def q11EdgeS001G038082P07LogP6 : Rat := ((965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521 : Rat) / 997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801)
theorem q11EdgeS001G038082P07LogH6_exact : hsum (q11EdgeS001G038082P07LogY ^ 2) 6 0 = q11EdgeS001G038082P07LogH6 := by
  have hBridge1 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt2 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge6 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge8 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P07LogH5_exact : hsum (q11EdgeS001G038082P07LogY ^ 2) 5 1 = q11EdgeS001G038082P07LogH5 := by
  have hBridge1 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt2 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge6 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge8 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P07LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9941533992982064996329 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 999608810962700457549801 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH6)) = q11EdgeS001G038082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 5 0 q11EdgeS001G038082P07LogH6 q11EdgeS001G038082P07LogH5 q11EdgeS001G038082P07LogH6_exact hBridge32
theorem q11EdgeS001G038082P07LogH4_exact : hsum (q11EdgeS001G038082P07LogY ^ 2) 4 2 = q11EdgeS001G038082P07LogH4 := by
  have hBridge1 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt2 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge6 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge8 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogH4 = N3.frac (1231685636280727068668308) (10995696920589705033047811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P07LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10995696920589705033047811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9941533992982064996329 : Int) * (1 : Int) * (10995696920589705033047811 : Int) = (9941533992982064996329 : Int) * 999608810962700457549801 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH5) = N3.frac (9941533992982064996329) (10995696920589705033047811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10995696920589705033047811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10995696920589705033047811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10995696920589705033047811 + (9941533992982064996329 : Int) * 9) * (10995696920589705033047811 : Int) = (1231685636280727068668308 : Int) * 9 * 10995696920589705033047811 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH5)) = N3.frac (1231685636280727068668308) (10995696920589705033047811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10995696920589705033047811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10995696920589705033047811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1231685636280727068668308 : Int) * 10995696920589705033047811 = (1231685636280727068668308 : Int) * 10995696920589705033047811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH5)) = q11EdgeS001G038082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 4 1 q11EdgeS001G038082P07LogH5 q11EdgeS001G038082P07LogH4 q11EdgeS001G038082P07LogH5_exact hBridge32
theorem q11EdgeS001G038082P07LogH3_exact : hsum (q11EdgeS001G038082P07LogY ^ 2) 3 3 = q11EdgeS001G038082P07LogH3 := by
  have hBridge1 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt2 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge6 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge8 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogH3 = N3.frac (11077109436849170146569171049153593271212917024935) (76939768671478314020066059539836647185970425749277) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P07LogH4 = N3.frac (1231685636280727068668308) (10995696920589705033047811) := rfl
  have hInt19 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10995696920589705033047811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10991395524496902002866579934262378169424346535611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9941533992982064996329 : Int) * (1231685636280727068668308 : Int) * (10991395524496902002866579934262378169424346535611 : Int) = (12244844621752591957513016413030728826938641332 : Int) * 999608810962700457549801 * 10995696920589705033047811 := rfl
  have hBridge23 : ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH4) = N3.frac (12244844621752591957513016413030728826938641332) (10991395524496902002866579934262378169424346535611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10991395524496902002866579934262378169424346535611 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (76939768671478314020066059539836647185970425749277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10991395524496902002866579934262378169424346535611 + (12244844621752591957513016413030728826938641332 : Int) * 7) * (76939768671478314020066059539836647185970425749277 : Int) = (11077109436849170146569171049153593271212917024935 : Int) * 7 * 10991395524496902002866579934262378169424346535611 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH4)) = N3.frac (11077109436849170146569171049153593271212917024935) (76939768671478314020066059539836647185970425749277) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (76939768671478314020066059539836647185970425749277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (76939768671478314020066059539836647185970425749277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11077109436849170146569171049153593271212917024935 : Int) * 76939768671478314020066059539836647185970425749277 = (11077109436849170146569171049153593271212917024935 : Int) * 76939768671478314020066059539836647185970425749277 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH4)) = q11EdgeS001G038082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 3 2 q11EdgeS001G038082P07LogH4 q11EdgeS001G038082P07LogH3 q11EdgeS001G038082P07LogH4_exact hBridge32
theorem q11EdgeS001G038082P07LogH2_exact : hsum (q11EdgeS001G038082P07LogY ^ 2) 2 4 = q11EdgeS001G038082P07LogH2 := by
  have hBridge1 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt2 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge6 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge8 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogH2 = N3.frac (77460287977493761141350288664568509202159221962407950079927212228849561952) (384548353387208344611062837130299048518470177653856808235886306834836219385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P07LogH3 = N3.frac (11077109436849170146569171049153593271212917024935) (76939768671478314020066059539836647185970425749277) := rfl
  have hInt19 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (76939768671478314020066059539836647185970425749277 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (76909670677441668922212567426059809703694035530771361647177261366967243877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9941533992982064996329 : Int) * (11077109436849170146569171049153593271212917024935 : Int) * (76909670677441668922212567426059809703694035530771361647177261366967243877 : Int) = (110123460010418443827544247701739899693037286327317686549990172376463615 : Int) * 999608810962700457549801 * 76939768671478314020066059539836647185970425749277 := rfl
  have hBridge23 : ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH3) = N3.frac (110123460010418443827544247701739899693037286327317686549990172376463615) (76909670677441668922212567426059809703694035530771361647177261366967243877) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (76909670677441668922212567426059809703694035530771361647177261366967243877 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384548353387208344611062837130299048518470177653856808235886306834836219385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 76909670677441668922212567426059809703694035530771361647177261366967243877 + (110123460010418443827544247701739899693037286327317686549990172376463615 : Int) * 5) * (384548353387208344611062837130299048518470177653856808235886306834836219385 : Int) = (77460287977493761141350288664568509202159221962407950079927212228849561952 : Int) * 5 * 76909670677441668922212567426059809703694035530771361647177261366967243877 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH3)) = N3.frac (77460287977493761141350288664568509202159221962407950079927212228849561952) (384548353387208344611062837130299048518470177653856808235886306834836219385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384548353387208344611062837130299048518470177653856808235886306834836219385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384548353387208344611062837130299048518470177653856808235886306834836219385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (77460287977493761141350288664568509202159221962407950079927212228849561952 : Int) * 384548353387208344611062837130299048518470177653856808235886306834836219385 = (77460287977493761141350288664568509202159221962407950079927212228849561952 : Int) * 384548353387208344611062837130299048518470177653856808235886306834836219385 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH3)) = q11EdgeS001G038082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 2 3 q11EdgeS001G038082P07LogH3 q11EdgeS001G038082P07LogH2 q11EdgeS001G038082P07LogH3_exact hBridge32
theorem q11EdgeS001G038082P07LogH1_exact : hsum (q11EdgeS001G038082P07LogY ^ 2) 1 5 = q11EdgeS001G038082P07LogH1 := by
  have hBridge1 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt2 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge6 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge8 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogH1 = N3.frac (128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003) (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P07LogH2 = N3.frac (77460287977493761141350288664568509202159221962407950079927212228849561952) (384548353387208344611062837130299048518470177653856808235886306834836219385) := rfl
  have hInt19 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384548353387208344611062837130299048518470177653856808235886306834836219385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9941533992982064996329 : Int) * (77460287977493761141350288664568509202159221962407950079927212228849561952 : Int) * (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) = (770074086034434194782923304907720694333503268237539080926021156930150136134230221350284138074208 : Int) * 999608810962700457549801 * 384548353387208344611062837130299048518470177653856808235886306834836219385 := rfl
  have hBridge23 : ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH2) = N3.frac (770074086034434194782923304907720694333503268237539080926021156930150136134230221350284138074208) (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 + (770074086034434194782923304907720694333503268237539080926021156930150136134230221350284138074208 : Int) * 3) * (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) = (128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003 : Int) * 3 * 384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH2)) = N3.frac (128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003) (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003 : Int) * 384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 = (128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003 : Int) * 384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH2)) = q11EdgeS001G038082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 1 4 q11EdgeS001G038082P07LogH2 q11EdgeS001G038082P07LogH1 q11EdgeS001G038082P07LogH2_exact hBridge32
theorem q11EdgeS001G038082P07LogH0_exact : hsum (q11EdgeS001G038082P07LogY ^ 2) 0 6 = q11EdgeS001G038082P07LogH0 := by
  have hBridge1 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt2 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge6 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge8 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P07LogH0 = N3.frac (385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372) (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P07LogH1 = N3.frac (128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003) (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385) := rfl
  have hInt19 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (9941533992982064996329 : Int) * (128902714848384993639657081975229808184414389527414991125531044395591062875859683940080799871105003 : Int) * (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) = (1281490721452893384755732022250586160635818371744283241771100796214583859204299997299656111836474156907142094444368533987 : Int) * 999608810962700457549801 * 384397922287051678334622476010966262470242658777532356133815069715982738219176361156191547199092385 := rfl
  have hBridge23 : ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH1) = N3.frac (1281490721452893384755732022250586160635818371744283241771100796214583859204299997299656111836474156907142094444368533987) (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 + (1281490721452893384755732022250586160635818371744283241771100796214583859204299997299656111836474156907142094444368533987 : Int) * 1) * (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) = (385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372 : Int) * 1 * 384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH1)) = N3.frac (385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372) (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372 : Int) * 384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 = (385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372 : Int) * 384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P07LogY ^ 2) * q11EdgeS001G038082P07LogH1)) = q11EdgeS001G038082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 0 5 q11EdgeS001G038082P07LogH1 q11EdgeS001G038082P07LogH0 q11EdgeS001G038082P07LogH1_exact hBridge32
theorem q11EdgeS001G038082P07LogP0_exact : (q11EdgeS001G038082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P07LogP0 := by
  have hBridge1 : q11EdgeS001G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P07LogP1_exact : (q11EdgeS001G038082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P07LogP1 := by
  have hBridge1 : q11EdgeS001G038082P07LogP1 = N3.frac (9941533992982064996329) (999608810962700457549801) := rfl
  have hBridge2 : q11EdgeS001G038082P07LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt4 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge8 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge10 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (9941533992982064996329 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 1 * 999608810962700457549801 := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogP0 * (q11EdgeS001G038082P07LogY ^ 2)) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9941533992982064996329 : Int) * 999608810962700457549801 = (9941533992982064996329 : Int) * 999608810962700457549801 := rfl
  have hBridge19 : (q11EdgeS001G038082P07LogP0 * (q11EdgeS001G038082P07LogY ^ 2)) = q11EdgeS001G038082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 0 q11EdgeS001G038082P07LogP0 q11EdgeS001G038082P07LogP1 q11EdgeS001G038082P07LogP0_exact hBridge19
theorem q11EdgeS001G038082P07LogP2_exact : (q11EdgeS001G038082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P07LogP2 := by
  have hBridge1 : q11EdgeS001G038082P07LogP2 = N3.frac (98834098133617921151680669087750678783476241) (999217774954263818442416357660216197220395139601) := rfl
  have hBridge2 : q11EdgeS001G038082P07LogP1 = N3.frac (9941533992982064996329) (999608810962700457549801) := rfl
  have hBridge3 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt4 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge8 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge10 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge9.trans hBridge8
  have hInt11 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (999217774954263818442416357660216197220395139601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9941533992982064996329 : Int) * (9941533992982064996329 : Int) * (999217774954263818442416357660216197220395139601 : Int) = (98834098133617921151680669087750678783476241 : Int) * 999608810962700457549801 * 999608810962700457549801 := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogP1 * (q11EdgeS001G038082P07LogY ^ 2)) = N3.frac (98834098133617921151680669087750678783476241) (999217774954263818442416357660216197220395139601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (999217774954263818442416357660216197220395139601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (999217774954263818442416357660216197220395139601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (98834098133617921151680669087750678783476241 : Int) * 999217774954263818442416357660216197220395139601 = (98834098133617921151680669087750678783476241 : Int) * 999217774954263818442416357660216197220395139601 := rfl
  have hBridge19 : (q11EdgeS001G038082P07LogP1 * (q11EdgeS001G038082P07LogY ^ 2)) = q11EdgeS001G038082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 1 q11EdgeS001G038082P07LogP1 q11EdgeS001G038082P07LogP2 q11EdgeS001G038082P07LogP1_exact hBridge19
theorem q11EdgeS001G038082P07LogP3_exact : (q11EdgeS001G038082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P07LogP3 := by
  have hBridge1 : q11EdgeS001G038082P07LogP3 = N3.frac (982562546261087829290580669152490891686844391964245924803523719289) (998826891914826869119643732805971554593429032867160540872431965804769401) := rfl
  have hBridge2 : q11EdgeS001G038082P07LogP2 = N3.frac (98834098133617921151680669087750678783476241) (999217774954263818442416357660216197220395139601) := rfl
  have hBridge3 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt4 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge8 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge10 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge9.trans hBridge8
  have hInt11 : (999217774954263818442416357660216197220395139601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998826891914826869119643732805971554593429032867160540872431965804769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (98834098133617921151680669087750678783476241 : Int) * (9941533992982064996329 : Int) * (998826891914826869119643732805971554593429032867160540872431965804769401 : Int) = (982562546261087829290580669152490891686844391964245924803523719289 : Int) * 999217774954263818442416357660216197220395139601 * 999608810962700457549801 := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogP2 * (q11EdgeS001G038082P07LogY ^ 2)) = N3.frac (982562546261087829290580669152490891686844391964245924803523719289) (998826891914826869119643732805971554593429032867160540872431965804769401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998826891914826869119643732805971554593429032867160540872431965804769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998826891914826869119643732805971554593429032867160540872431965804769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (982562546261087829290580669152490891686844391964245924803523719289 : Int) * 998826891914826869119643732805971554593429032867160540872431965804769401 = (982562546261087829290580669152490891686844391964245924803523719289 : Int) * 998826891914826869119643732805971554593429032867160540872431965804769401 := rfl
  have hBridge19 : (q11EdgeS001G038082P07LogP2 * (q11EdgeS001G038082P07LogY ^ 2)) = q11EdgeS001G038082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 2 q11EdgeS001G038082P07LogP2 q11EdgeS001G038082P07LogP3 q11EdgeS001G038082P07LogP2_exact hBridge19
theorem q11EdgeS001G038082P07LogP4_exact : (q11EdgeS001G038082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P07LogP4 := by
  have hBridge1 : q11EdgeS001G038082P07LogP4 = N3.frac (9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081) (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201) := rfl
  have hBridge2 : q11EdgeS001G038082P07LogP3 = N3.frac (982562546261087829290580669152490891686844391964245924803523719289) (998826891914826869119643732805971554593429032867160540872431965804769401) := rfl
  have hBridge3 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt4 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge8 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge10 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge9.trans hBridge8
  have hInt11 : (998826891914826869119643732805971554593429032867160540872431965804769401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (982562546261087829290580669152490891686844391964245924803523719289 : Int) * (9941533992982064996329 : Int) * (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 : Int) = (9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081 : Int) * 998826891914826869119643732805971554593429032867160540872431965804769401 * 999608810962700457549801 := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogP3 * (q11EdgeS001G038082P07LogY ^ 2)) = N3.frac (9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081) (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081 : Int) * 998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 = (9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081 : Int) * 998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 := rfl
  have hBridge19 : (q11EdgeS001G038082P07LogP3 * (q11EdgeS001G038082P07LogY ^ 2)) = q11EdgeS001G038082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 3 q11EdgeS001G038082P07LogP3 q11EdgeS001G038082P07LogP4 q11EdgeS001G038082P07LogP3_exact hBridge19
theorem q11EdgeS001G038082P07LogP5_exact : (q11EdgeS001G038082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P07LogP5 := by
  have hBridge1 : q11EdgeS001G038082P07LogP5 = N3.frac (97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649) (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001) := rfl
  have hBridge2 : q11EdgeS001G038082P07LogP4 = N3.frac (9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081) (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201) := rfl
  have hBridge3 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt4 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge8 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge10 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge9.trans hBridge8
  have hInt11 : (998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9768178953885617445176709079545394714700673073012769284493668387931285303117816211490081 : Int) * (9941533992982064996329 : Int) * (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 : Int) = (97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649 : Int) * 998436161784549813856162275353159123299331581240343782165753427833721397971886652353744278439201 * 999608810962700457549801 := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogP4 * (q11EdgeS001G038082P07LogY ^ 2)) = N3.frac (97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649) (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649 : Int) * 998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 = (97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649 : Int) * 998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 := rfl
  have hBridge19 : (q11EdgeS001G038082P07LogP4 * (q11EdgeS001G038082P07LogY ^ 2)) = q11EdgeS001G038082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 4 q11EdgeS001G038082P07LogP4 q11EdgeS001G038082P07LogP5 q11EdgeS001G038082P07LogP4_exact hBridge19
theorem q11EdgeS001G038082P07LogP6_exact : (q11EdgeS001G038082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P07LogP6 := by
  have hBridge1 : q11EdgeS001G038082P07LogP6 = N3.frac (965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521) (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801) := rfl
  have hBridge2 : q11EdgeS001G038082P07LogP5 = N3.frac (97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649) (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001) := rfl
  have hBridge3 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hInt4 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge8 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge10 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge9.trans hBridge8
  have hInt11 : (998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (97110683119585852939621143717578936624213932490116916195629437203741113803213274496447951062324855084884912649 : Int) * (9941533992982064996329 : Int) * (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 : Int) = (965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521 : Int) * 998045584503616265598733124756563347938466115264506472285315395375888651001567540228832028914409364826105007445008149001 * 999608810962700457549801 := rfl
  have hBridge15 : (q11EdgeS001G038082P07LogP5 * (q11EdgeS001G038082P07LogY ^ 2)) = N3.frac (965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521) (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521 : Int) * 997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 = (965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521 : Int) * 997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 := rfl
  have hBridge19 : (q11EdgeS001G038082P07LogP5 * (q11EdgeS001G038082P07LogY ^ 2)) = q11EdgeS001G038082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07LogY ^ 2) 5 q11EdgeS001G038082P07LogP5 q11EdgeS001G038082P07LogP6 q11EdgeS001G038082P07LogP5_exact hBridge19
def q11EdgeS001G038082P07LogPositive : QI := ⟨((271045279565 : Rat) / 549755813888), ((135522639783 : Rat) / 274877906944)⟩
theorem q11EdgeS001G038082P07LogPositive_exact : logPos q11EdgeS001G038082P07LogArgument q11EdgeS001G038082P07LogK = q11EdgeS001G038082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P07LogArgument q11EdgeS001G038082P07LogK q11EdgeS001G038082P07LogDown q11EdgeS001G038082P07LogUp q11EdgeS001G038082P07LogY q11EdgeS001G038082P07LogH0 q11EdgeS001G038082P07LogP6 q11EdgeS001G038082P07LogPositive
    q11EdgeS001G038082P07LogDown_exact q11EdgeS001G038082P07LogUp_exact q11EdgeS001G038082P07LogY_exact q11EdgeS001G038082P07LogH0_exact q11EdgeS001G038082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P07LogDown = N3.frac (450048572461) (549755813888) := rfl
  have hBridge5 : q11EdgeS001G038082P07LogUp = N3.frac (900097144923) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P07LogY = N3.frac (-99707241427) (999804386349) := rfl
  have hBridge7 : q11EdgeS001G038082P07LogH0 = N3.frac (385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372) (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385) := rfl
  have hBridge8 : q11EdgeS001G038082P07LogP6 = N3.frac (965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521) (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (450048572461 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 450048572460 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (999804386349 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 999804386348 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-99707241427 : Int) * 1 < (0 : Int) * 999804386349 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 99707241426 rfl
  have hBridge16 : q11EdgeS001G038082P07LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082P07LogY) = N3.frac (99707241427) (999804386349) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-99707241427) (999804386349))
  have hInt18 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-99707241427 : Int) * (385529040755345155640267985053527475116945272748579275071617528015931714494807802985399987243884079614957569960772505899372 : Int) * (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 : Int) = (-38440037143712921874139090748710891479462997368688957650814411581289439759479836950228727884288670255370263628439987165132465771683844 : Int) * 999804386349 * 384247550033892262255512253031276888956309454376834991829846427219717130635603502988100331132047605458050427866328137365385 := rfl
  have hBridge22 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0) = N3.frac (-38440037143712921874139090748710891479462997368688957650814411581289439759479836950228727884288670255370263628439987165132465771683844) (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-38440037143712921874139090748710891479462997368688957650814411581289439759479836950228727884288670255370263628439987165132465771683844 : Int) * (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 : Int) = (-76880074287425843748278181497421782958925994737377915301628823162578879518959673900457455768577340510740527256879974330264931543367688 : Int) * 1 * 384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) = N3.frac (-76880074287425843748278181497421782958925994737377915301628823162578879518959673900457455768577340510740527256879974330264931543367688) (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (997460005043944254660867760940963927165302156882875645771241387751034553913927486064873949985673723837049213401746228612864211852581184592938858048219867549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (99707241427 : Int) * (965429157315072360622899486805377618756491479939116905676482694929263336335921520184283004391613283756419034967127223532027670665521 : Int) * (997460005043944254660867760940963927165302156882875645771241387751034553913927486064873949985673723837049213401746228612864211852581184592938858048219867549 : Int) = (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467 : Int) * 999804386349 * 997655160012233236808983513795696312189016686238970772302493768233443445606624617816151447016993651024169871159487935651247405420259718785898801 := rfl
  have hBridge32 : ((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) = N3.frac (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467) (997460005043944254660867760940963927165302156882875645771241387751034553913927486064873949985673723837049213401746228612864211852581184592938858048219867549) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (999804386349 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-99707241427 : Int) * (-99707241427 : Int) * (999608810962700457549801 : Int) = (9941533992982064996329 : Int) * 999804386349 * 999804386349 := rfl
  have hBridge37 : (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) = N3.frac (9941533992982064996329) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082P07LogY ^ 2) = (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogY) := pow_two q11EdgeS001G038082P07LogY
  have hBridge39 : (q11EdgeS001G038082P07LogY ^ 2) = N3.frac (9941533992982064996329) (999608810962700457549801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 999608810962700457549801 - (9941533992982064996329 : Int) * 1) * (999608810962700457549801 : Int) = (989667276969718392553472 : Int) * 1 * 999608810962700457549801 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2)) = N3.frac (989667276969718392553472) (999608810962700457549801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (997460005043944254660867760940963927165302156882875645771241387751034553913927486064873949985673723837049213401746228612864211852581184592938858048219867549 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (999608810962700457549801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (987539841838065458774317192047717170124827414328725511320374184257664121126188842688181270828785744195436881646396964047241065719189746249465657827658825728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (989667276969718392553472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467 : Int) * 999608810962700457549801 * (987539841838065458774317192047717170124827414328725511320374184257664121126188842688181270828785744195436881646396964047241065719189746249465657827658825728 : Int) = (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467 : Int) * 997460005043944254660867760940963927165302156882875645771241387751034553913927486064873949985673723837049213401746228612864211852581184592938858048219867549 * (989667276969718392553472 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))) = N3.frac (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467) (987539841838065458774317192047717170124827414328725511320374184257664121126188842688181270828785744195436881646396964047241065719189746249465657827658825728) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (987539841838065458774317192047717170124827414328725511320374184257664121126188842688181270828785744195436881646396964047241065719189746249465657827658825728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467 : Int) * (493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 : Int) = (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467 : Int) * 1 * 987539841838065458774317192047717170124827414328725511320374184257664121126188842688181270828785744195436881646396964047241065719189746249465657827658825728 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2)))) = N3.frac (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467) (493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G038082P07LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G038082P07LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G038082P07LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082P07LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((900097144923 : Int) * 549755813888 - (450048572461 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS001G038082P07LogUp - q11EdgeS001G038082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (900097144922 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (450048572461 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (900097144922 : Int) = (1 : Int) * 1099511627776 * (450048572461 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082P07LogUp - q11EdgeS001G038082P07LogDown) / q11EdgeS001G038082P07LogDown) = N3.frac (1) (900097144922) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (190101419553827600814056059469185555249029277258279660929172030469600343316791352217474894634541255757621599716931415579093905150944026153022139131824323952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-76880074287425843748278181497421782958925994737377915301628823162578879518959673900457455768577340510740527256879974330264931543367688 : Int) * 493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 - (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467 : Int) * 384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365) * (190101419553827600814056059469185555249029277258279660929172030469600343316791352217474894634541255757621599716931415579093905150944026153022139131824323952640 : Int) = (-38042846886670259152933695980752514107902995543957615276260285983925988837301739592862968261551454418203639522459924330278281550656270426332404677667267816163 : Int) * 384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 * 493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) = N3.frac (-38042846886670259152933695980752514107902995543957615276260285983925988837301739592862968261551454418203639522459924330278281550656270426332404677667267816163) (190101419553827600814056059469185555249029277258279660929172030469600343316791352217474894634541255757621599716931415579093905150944026153022139131824323952640) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082P07LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (190101419553827600814056059469185555249029277258279660929172030469600343316791352217474894634541255757621599716931415579093905150944026153022139131824323952640 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (18129484134085426408200841853064113163855483747318235485951617285690340358428130361316194022611737800371322604840413625630751147360231986334051049406464000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-38042846886670259152933695980752514107902995543957615276260285983925988837301739592862968261551454418203639522459924330278281550656270426332404677667267816163 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 190101419553827600814056059469185555249029277258279660929172030469600343316791352217474894634541255757621599716931415579093905150944026153022139131824323952640) * (18129484134085426408200841853064113163855483747318235485951617285690340358428130361316194022611737800371322604840413625630751147360231986334051049406464000000000000000000000 : Int) = (8938352212668285250680341341660226031489630149456187295096471103196586912411360635368028969213653235856839410731605915191498457919274005482229457190144774707457006697449613 : Int) * 190101419553827600814056059469185555249029277258279660929172030469600343316791352217474894634541255757621599716931415579093905150944026153022139131824323952640 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) + ((q11EdgeS001G038082P07LogK : Rat) * L2.lo)) = N3.frac (8938352212668285250680341341660226031489630149456187295096471103196586912411360635368028969213653235856839410731605915191498457919274005482229457190144774707457006697449613) (18129484134085426408200841853064113163855483747318235485951617285690340358428130361316194022611737800371322604840413625630751147360231986334051049406464000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-76880074287425843748278181497421782958925994737377915301628823162578879518959673900457455768577340510740527256879974330264931543367688 : Int) * 493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 + (96260278069079082966602247235658187195255859513758056575462246819499648163305228585539159049767486937521530180445709085332078625891548111738467 : Int) * 384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365) * (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 : Int) = (-12680948962198712912940168362289410125843846246605756088144897426787627635750241621259074411846863088578439519172677584013112784886854908596822728540409732191 : Int) * 384172385967742327416351802784586205066868789104978521207270035789319375988492628636292439416720556662840971094791092778470927519129365 * 493769920919032729387158596023858585062413707164362755660187092128832060563094421344090635414392872097718440823198482023620532859594873124732828913829412864 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) = N3.frac (-12680948962198712912940168362289410125843846246605756088144897426787627635750241621259074411846863088578439519172677584013112784886854908596822728540409732191) (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (900097144922 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-12680948962198712912940168362289410125843846246605756088144897426787627635750241621259074411846863088578439519172677584013112784886854908596822728540409732191 : Int) * 900097144922 + (1 : Int) * 63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880) * (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 : Int) = (-12680948962128312578699838011048528838650654161969811514605526595454607166794257567244367061987451926722999471964664064256269731684267840582680988292164525151 : Int) * 63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 * 900097144922 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) + ((q11EdgeS001G038082P07LogUp - q11EdgeS001G038082P07LogDown) / q11EdgeS001G038082P07LogDown)) = N3.frac (-12680948962128312578699838011048528838650654161969811514605526595454607166794257567244367061987451926722999471964664064256269731684267840582680988292164525151) (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082P07LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (6043161378028475469400280617688037721285161249106078495317205761896780119476043453772064674203912600123774201613471208543583715786743995444683683135488000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-12680948962128312578699838011048528838650654161969811514605526595454607166794257567244367061987451926722999471964664064256269731684267840582680988292164525151 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880) * (6043161378028475469400280617688037721285161249106078495317205761896780119476043453772064674203912600123774201613471208543583715786743995444683683135488000000000000000000000 : Int) = (2979450737565165207138003647927852850110301760148336943916432326948645597474883010149514861524189203410794843695116597320095724278513746766687964470159236262623040570566609 : Int) * 63367139851275866938018686489728518416343092419426553643057343489866781105597117405824964878180418585873866572310471859697968383648008717674046377274774650880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) + ((q11EdgeS001G038082P07LogUp - q11EdgeS001G038082P07LogDown) / q11EdgeS001G038082P07LogDown)) + ((q11EdgeS001G038082P07LogK : Rat) * L2.hi)) = N3.frac (2979450737565165207138003647927852850110301760148336943916432326948645597474883010149514861524189203410794843695116597320095724278513746766687964470159236262623040570566609) (6043161378028475469400280617688037721285161249106078495317205761896780119476043453772064674203912600123774201613471208543583715786743995444683683135488000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (18129484134085426408200841853064113163855483747318235485951617285690340358428130361316194022611737800371322604840413625630751147360231986334051049406464000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (542090559130 : Int) * 18129484134085426408200841853064113163855483747318235485951617285690340358428130361316194022611737800371322604840413625630751147360231986334051049406464000000000000000000000 ≤ (8938352212668285250680341341660226031489630149456187295096471103196586912411360635368028969213653235856839410731605915191498457919274005482229457190144774707457006697449613 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1284951500172342547912477467239388592408741401731931101376200052563274022046588327666452976316558120588796124110287829017618773593405985959663987480527639449357937371250688 rfl
  have hInt115 : (8938352212668285250680341341660226031489630149456187295096471103196586912411360635368028969213653235856839410731605915191498457919274005482229457190144774707457006697449613 : Int) * 1099511627776 < ((542090559130 : Int)+1) * 18129484134085426408200841853064113163855483747318235485951617285690340358428130361316194022611737800371322604840413625630751147360231986334051049406464000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16844532633913083860288364385824724571446742345586304384575417233127066336381542033649741046295179679782526480730125796613132373766826000374387061925936360550642062628749311 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) + ((q11EdgeS001G038082P07LogK : Rat) * L2.lo))) = N3.frac (542090559130) 1099511627776 := root129_rdn_cert (542090559130 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (6043161378028475469400280617688037721285161249106078495317205761896780119476043453772064674203912600123774201613471208543583715786743995444683683135488000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((542090559132 : Int)-1) * 6043161378028475469400280617688037721285161249106078495317205761896780119476043453772064674203912600123774201613471208543583715786743995444683683135488000000000000000000000 < (2979450737565165207138003647927852850110301760148336943916432326948645597474883010149514861524189203410794843695116597320095724278513746766687964470159236262623040570566609 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4357862127950803913369079771686628025847414967594491646652361962811315149708924263672169731855033042565410800371168444263688840868245934503710092496697965226180056222531583 rfl
  have hInt119 : (2979450737565165207138003647927852850110301760148336943916432326948645597474883010149514861524189203410794843695116597320095724278513746766687964470159236262623040570566609 : Int) * 1099511627776 ≤ (542090559132 : Int) * 6043161378028475469400280617688037721285161249106078495317205761896780119476043453772064674203912600123774201613471208543583715786743995444683683135488000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1685299250077671556031200846001409695437746281511586848664843799085464969767119190099894942348879557558363401242302764279894874918498060940973590638790034773819943777468416 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) + ((q11EdgeS001G038082P07LogUp - q11EdgeS001G038082P07LogDown) / q11EdgeS001G038082P07LogDown)) + ((q11EdgeS001G038082P07LogK : Rat) * L2.hi))) = N3.frac (542090559132) 1099511627776 := root129_rup_cert (542090559132 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082P07LogPositive.lo = N3.frac (271045279565) (549755813888) := rfl
  have hBridge122 : q11EdgeS001G038082P07LogPositive.hi = N3.frac (135522639783) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (542090559130 : Int) * 549755813888 = (271045279565 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) + ((q11EdgeS001G038082P07LogK : Rat) * L2.lo))) = q11EdgeS001G038082P07LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (542090559132 : Int) * 274877906944 = (135522639783 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082P07LogY * q11EdgeS001G038082P07LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P07LogY) * q11EdgeS001G038082P07LogP6) / ((1 : Rat) - (q11EdgeS001G038082P07LogY ^ 2))))) + ((q11EdgeS001G038082P07LogUp - q11EdgeS001G038082P07LogDown) / q11EdgeS001G038082P07LogDown)) + ((q11EdgeS001G038082P07LogK : Rat) * L2.hi))) = q11EdgeS001G038082P07LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082P07LogValue : QI := ⟨((271045279565 : Rat) / 549755813888), ((135522639783 : Rat) / 274877906944)⟩
theorem q11EdgeS001G038082P07LogValue_exact : logI q11EdgeS001G038082P07LogArgument = q11EdgeS001G038082P07LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P07LogArgument q11EdgeS001G038082P07LogK q11EdgeS001G038082P07LogPositive q11EdgeS001G038082P07LogValue q11EdgeS001G038082P07LogK_exact q11EdgeS001G038082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P07LogArgument = N3.frac (40263379581185407391166011811591836629529) (24591820045648200799591916847565031640625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24591820045648200799591916847565031640625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24591820045648200799591916847565031640624 rfl
  have hInt7 : (0 : Int) * 24591820045648200799591916847565031640625 < (40263379581185407391166011811591836629529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40263379581185407391166011811591836629528 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P07LogPositive.lo = N3.frac (271045279565) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G038082P07LogPositive.hi = N3.frac (135522639783) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G038082P07LogValue.lo = N3.frac (271045279565) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G038082P07LogValue.hi = N3.frac (135522639783) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (271045279565 : Int) * 549755813888 = (271045279565 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G038082P07LogPositive.lo = q11EdgeS001G038082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135522639783 : Int) * 274877906944 = (135522639783 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G038082P07LogPositive.hi = q11EdgeS001G038082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P07AtanMagnitude : Rat := ((199494700999628607227 : Rat) / 21569512146875000000)
def q11EdgeS001G038082P07AtanReduced : Rat := ((21569512146875000000 : Rat) / 199494700999628607227)
def q11EdgeS001G038082P07AtanRatio : Rat := ((21569512146875000000 : Rat) / 199494700999628607227)
def q11EdgeS001G038082P07AtanDown : Rat := ((29719999193 : Rat) / 274877906944)
def q11EdgeS001G038082P07AtanUp : Rat := ((118879996773 : Rat) / 1099511627776)
def q11EdgeS001G038082P07AtanIndex : Nat := 0
theorem q11EdgeS001G038082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P07AtanArgument = q11EdgeS001G038082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P07AtanArgument = N3.frac (199494700999628607227) (21569512146875000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21569512146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21569512146874999999 rfl
  have hInt5 : (0 : Int) * 21569512146875000000 ≤ (199494700999628607227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199494700999628607227 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P07AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P07AtanMagnitude = N3.frac (199494700999628607227) (21569512146875000000) := rfl
  have hInt8 : (21569512146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (21569512146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199494700999628607227 : Int) * 21569512146875000000 = (199494700999628607227 : Int) * 21569512146875000000 := rfl
  have hBridge11 : q11EdgeS001G038082P07AtanArgument = q11EdgeS001G038082P07AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P07AtanMagnitude = q11EdgeS001G038082P07AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P07AtanMagnitude = N3.frac (199494700999628607227) (21569512146875000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (21569512146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21569512146874999999 rfl
  have hInt5 : (1 : Int) * 21569512146875000000 < (199494700999628607227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177925188852753607226 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (21569512146875000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 21569512146875000000 * (199494700999628607227 : Int) = (21569512146875000000 : Int) * 1 * (199494700999628607227 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P07AtanMagnitude) = N3.frac (21569512146875000000) (199494700999628607227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P07AtanReduced = N3.frac (21569512146875000000) (199494700999628607227) := rfl
  have hInt14 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (21569512146875000000 : Int) * 199494700999628607227 = (21569512146875000000 : Int) * 199494700999628607227 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P07AtanMagnitude) = q11EdgeS001G038082P07AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P07AtanIndex_exact : atIdx q11EdgeS001G038082P07AtanReduced = q11EdgeS001G038082P07AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P07AtanReduced = N3.frac (21569512146875000000) (199494700999628607227) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (199494700999628607227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 199494700999628607226 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (21569512146875000000 : Int) * 8 < (1 : Int) * 199494700999628607227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26938603824628607226 rfl
  have hBridge13 : q11EdgeS001G038082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P07AtanIndex]
theorem q11EdgeS001G038082P07AtanRatio_exact : (q11EdgeS001G038082P07AtanReduced - (q11EdgeS001G038082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P07AtanReduced * ((q11EdgeS001G038082P07AtanIndex : Rat) / 4)) = q11EdgeS001G038082P07AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P07AtanReduced = N3.frac (21569512146875000000) (199494700999628607227) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((21569512146875000000 : Int) * 1 - (0 : Int) * 199494700999628607227) * (199494700999628607227 : Int) = (21569512146875000000 : Int) * 199494700999628607227 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P07AtanReduced - ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (21569512146875000000) (199494700999628607227) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (21569512146875000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 199494700999628607227 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P07AtanReduced * ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P07AtanReduced * ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (21569512146875000000 : Int) * 1 * (199494700999628607227 : Int) = (21569512146875000000 : Int) * 199494700999628607227 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P07AtanReduced - ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P07AtanReduced * ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (21569512146875000000) (199494700999628607227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P07AtanRatio = N3.frac (21569512146875000000) (199494700999628607227) := rfl
  have hInt35 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (199494700999628607227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (21569512146875000000 : Int) * 199494700999628607227 = (21569512146875000000 : Int) * 199494700999628607227 := rfl
  have hBridge38 : ((q11EdgeS001G038082P07AtanReduced - ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P07AtanReduced * ((q11EdgeS001G038082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P07AtanDown_exact : rdn q11EdgeS001G038082P07AtanRatio = q11EdgeS001G038082P07AtanDown := by
  have hBridge1 : q11EdgeS001G038082P07AtanRatio = N3.frac (21569512146875000000) (199494700999628607227) := rfl
  have hInt2 : 0 < (199494700999628607227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118879996772 : Int) * 199494700999628607227 ≤ (21569512146875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 77781641255384128756 rfl
  have hInt4 : (21569512146875000000 : Int) * 1099511627776 < ((118879996772 : Int)+1) * 199494700999628607227 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 121713059744244478470 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P07AtanRatio) = N3.frac (118879996772) 1099511627776 := root129_rdn_cert (118879996772 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118879996772 : Int) * 274877906944 = (29719999193 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P07AtanRatio) = q11EdgeS001G038082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P07AtanUp_exact : rup q11EdgeS001G038082P07AtanRatio = q11EdgeS001G038082P07AtanUp := by
  have hBridge1 : q11EdgeS001G038082P07AtanRatio = N3.frac (21569512146875000000) (199494700999628607227) := rfl
  have hInt2 : 0 < (199494700999628607227 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118879996773 : Int)-1) * 199494700999628607227 < (21569512146875000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 77781641255384128755 rfl
  have hInt4 : (21569512146875000000 : Int) * 1099511627776 ≤ (118879996773 : Int) * 199494700999628607227 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 121713059744244478471 rfl
  have hBridge5 : (rup q11EdgeS001G038082P07AtanRatio) = N3.frac (118879996773) 1099511627776 := root129_rup_cert (118879996773 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P07AtanUp = N3.frac (118879996773) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118879996773 : Int) * 1099511627776 = (118879996773 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P07AtanRatio) = q11EdgeS001G038082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P07AtanH0 : Rat := ((8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773 : Rat) / (3465 * 2 ^ 380))
def q11EdgeS001G038082P07AtanH1 : Rat := ((37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683 : Rat) / (3465 * 2 ^ 304))
def q11EdgeS001G038082P07AtanH2 : Rat := ((296458266014965812821904959838843826248414538936439088063819963255946453 : Rat) / (3465 * 2 ^ 228))
def q11EdgeS001G038082P07AtanH3 : Rat := ((560100363540006102066885071086355341525353676639 : Rat) / (693 * 2 ^ 152))
def q11EdgeS001G038082P07AtanH4 : Rat := ((823186995816770271749255 : Rat) / (99 * 2 ^ 76))
def q11EdgeS001G038082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P07AtanP1 : Rat := ((883278352031920651249 : Rat) / (1 * 2 ^ 76))
def q11EdgeS001G038082P07AtanP2 : Rat := ((780180647168225544460985851272160285260001 : Rat) / (1 * 2 ^ 152))
def q11EdgeS001G038082P07AtanP3 : Rat := ((689116676317947600025278358045903113289485586246964847210391249 : Rat) / (1 * 2 ^ 228))
def q11EdgeS001G038082P07AtanP4 : Rat := ((608681842215831237267298249215914696309336753960529981823127855364507117588170520001 : Rat) / (1 * 2 ^ 304))
def q11EdgeS001G038082P07AtanP5 : Rat := ((537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249 : Rat) / (1 * 2 ^ 380))
def q11EdgeS001G038082P07AtanP6 : Rat := ((474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS001G038082P07AtanH6_exact : hsum (-q11EdgeS001G038082P07AtanDown ^ 2) 6 0 = q11EdgeS001G038082P07AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge8 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (-883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P07AtanH5_exact : hsum (-q11EdgeS001G038082P07AtanDown ^ 2) 5 1 = q11EdgeS001G038082P07AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge8 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (-883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P07AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-883278352031920651249 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH6)) = q11EdgeS001G038082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P07AtanDown ^ 2) 5 0 q11EdgeS001G038082P07AtanH6 q11EdgeS001G038082P07AtanH5 q11EdgeS001G038082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_e75855532cfb9174 : q11EdgeS001G038082P07AtanH4 = N3.frac (823186995816770271749255) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanH4_exact : hsum (-q11EdgeS001G038082P07AtanDown ^ 2) 4 2 = q11EdgeS001G038082P07AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge8 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (-883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P07AtanH4 = N3.frac (823186995816770271749255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e75855532cfb9174
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P07AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-883278352031920651249 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-883278352031920651249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH5) = N3.frac (-883278352031920651249) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-883278352031920651249 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (823186995816770271749255 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH5)) = N3.frac (823186995816770271749255) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (823186995816770271749255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (823186995816770271749255 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH5)) = q11EdgeS001G038082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P07AtanDown ^ 2) 4 1 q11EdgeS001G038082P07AtanH5 q11EdgeS001G038082P07AtanH4 q11EdgeS001G038082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_1d002e940cfaaaba : q11EdgeS001G038082P07AtanH3 = N3.frac (560100363540006102066885071086355341525353676639) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanH3_exact : hsum (-q11EdgeS001G038082P07AtanDown ^ 2) 3 3 = q11EdgeS001G038082P07AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge8 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (-883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P07AtanH3 = N3.frac (560100363540006102066885071086355341525353676639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1d002e940cfaaaba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P07AtanH4 = N3.frac (823186995816770271749255) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_e75855532cfb9174
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-883278352031920651249 : Int) * (823186995816770271749255 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-727103253079144404599453259377818926030569495 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH4) = N3.frac (-727103253079144404599453259377818926030569495) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-727103253079144404599453259377818926030569495 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (560100363540006102066885071086355341525353676639 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH4)) = N3.frac (560100363540006102066885071086355341525353676639) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (560100363540006102066885071086355341525353676639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (560100363540006102066885071086355341525353676639 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH4)) = q11EdgeS001G038082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P07AtanDown ^ 2) 3 2 q11EdgeS001G038082P07AtanH4 q11EdgeS001G038082P07AtanH3 q11EdgeS001G038082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_0c6793b4b49744af : q11EdgeS001G038082P07AtanH2 = N3.frac (296458266014965812821904959838843826248414538936439088063819963255946453) (((3465 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanH2_exact : hsum (-q11EdgeS001G038082P07AtanDown ^ 2) 2 4 = q11EdgeS001G038082P07AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge8 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (-883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P07AtanH2 = N3.frac (296458266014965812821904959838843826248414538936439088063819963255946453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c6793b4b49744af
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P07AtanH3 = N3.frac (560100363540006102066885071086355341525353676639) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_1d002e940cfaaaba
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-883278352031920651249 : Int) * (560100363540006102066885071086355341525353676639 : Int) * (((693 * 2 ^ 228 : Nat) : Int) : Int) = (-494724526080096244272580689205967732174823684138155921331373437472111 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH3) = N3.frac (-494724526080096244272580689205967732174823684138155921331373437472111) (((693 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 228 : Nat) : Int) + (-494724526080096244272580689205967732174823684138155921331373437472111 : Int) * 5) * (((3465 * 2 ^ 228 : Nat) : Int) : Int) = (296458266014965812821904959838843826248414538936439088063819963255946453 : Int) * 5 * ((693 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH3)) = N3.frac (296458266014965812821904959838843826248414538936439088063819963255946453) (((3465 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (296458266014965812821904959838843826248414538936439088063819963255946453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) = (296458266014965812821904959838843826248414538936439088063819963255946453 : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH3)) = q11EdgeS001G038082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P07AtanDown ^ 2) 2 3 q11EdgeS001G038082P07AtanH3 q11EdgeS001G038082P07AtanH2 q11EdgeS001G038082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_742cd93b9d9abb37 : q11EdgeS001G038082P07AtanH1 = N3.frac (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683) (((3465 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanH1_exact : hsum (-q11EdgeS001G038082P07AtanDown ^ 2) 1 5 = q11EdgeS001G038082P07AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge8 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (-883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P07AtanH1 = N3.frac (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_742cd93b9d9abb37
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P07AtanH2 = N3.frac (296458266014965812821904959838843826248414538936439088063819963255946453) (((3465 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_0c6793b4b49744af
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-883278352031920651249 : Int) * (296458266014965812821904959838843826248414538936439088063819963255946453 : Int) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (-261855168651939751405019675152826001204913021585670142989964971477429732907902517251631569797 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH2) = N3.frac (-261855168651939751405019675152826001204913021585670142989964971477429732907902517251631569797) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) + (-261855168651939751405019675152826001204913021585670142989964971477429732907902517251631569797 : Int) * 3) * (((3465 * 2 ^ 304 : Nat) : Int) : Int) = (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683 : Int) * 3 * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH2)) = N3.frac (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683) (((3465 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) = (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683 : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH2)) = q11EdgeS001G038082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P07AtanDown ^ 2) 1 4 q11EdgeS001G038082P07AtanH2 q11EdgeS001G038082P07AtanH1 q11EdgeS001G038082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3ec97c5f7bfc7cfb : q11EdgeS001G038082P07AtanH0 = N3.frac (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773) (((3465 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanH0_exact : hsum (-q11EdgeS001G038082P07AtanDown ^ 2) 0 6 = q11EdgeS001G038082P07AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt2 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge8 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (-883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P07AtanH0 = N3.frac (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ec97c5f7bfc7cfb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P07AtanH1 = N3.frac (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683) (((3465 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_742cd93b9d9abb37
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-883278352031920651249 : Int) * (37382569674009363122835856646652482415026222893360831768765910532591536686718559813017551938683 : Int) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (-33019214536377443461063525525168095912143294708502584564233509357414231255023100090201303541481205216166443875365067 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((3465 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH1) = N3.frac (-33019214536377443461063525525168095912143294708502584564233509357414231255023100090201303541481205216166443875365067) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) + (-33019214536377443461063525525168095912143294708502584564233509357414231255023100090201303541481205216166443875365067 : Int) * 1) * (((3465 * 2 ^ 380 : Nat) : Int) : Int) = (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773 : Int) * 1 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH1)) = N3.frac (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773) (((3465 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) = (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773 : Int) * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P07AtanDown ^ 2)) * q11EdgeS001G038082P07AtanH1)) = q11EdgeS001G038082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P07AtanDown ^ 2) 0 5 q11EdgeS001G038082P07AtanH1 q11EdgeS001G038082P07AtanH0 q11EdgeS001G038082P07AtanH1_exact hBridge33
theorem q11EdgeS001G038082P07AtanP0_exact : (q11EdgeS001G038082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P07AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9725d1cef9d378ca : q11EdgeS001G038082P07AtanP1 = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanP1_exact : (q11EdgeS001G038082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P07AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P07AtanP1 = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9725d1cef9d378ca
  have hBridge2 : q11EdgeS001G038082P07AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge10 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (883278352031920651249 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07AtanP0 * (q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (883278352031920651249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (883278352031920651249 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P07AtanP0 * (q11EdgeS001G038082P07AtanDown ^ 2)) = q11EdgeS001G038082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07AtanDown ^ 2) 0 q11EdgeS001G038082P07AtanP0 q11EdgeS001G038082P07AtanP1 q11EdgeS001G038082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_036969246f99d61e : q11EdgeS001G038082P07AtanP2 = N3.frac (780180647168225544460985851272160285260001) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanP2_exact : (q11EdgeS001G038082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P07AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P07AtanP2 = N3.frac (780180647168225544460985851272160285260001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_036969246f99d61e
  have hBridge2 : q11EdgeS001G038082P07AtanP1 = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_9725d1cef9d378ca
  have hBridge3 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge10 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (883278352031920651249 : Int) * (883278352031920651249 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (780180647168225544460985851272160285260001 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07AtanP1 * (q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (780180647168225544460985851272160285260001) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (780180647168225544460985851272160285260001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (780180647168225544460985851272160285260001 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P07AtanP1 * (q11EdgeS001G038082P07AtanDown ^ 2)) = q11EdgeS001G038082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07AtanDown ^ 2) 1 q11EdgeS001G038082P07AtanP1 q11EdgeS001G038082P07AtanP2 q11EdgeS001G038082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_37d0631599c69214 : q11EdgeS001G038082P07AtanP3 = N3.frac (689116676317947600025278358045903113289485586246964847210391249) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanP3_exact : (q11EdgeS001G038082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P07AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P07AtanP3 = N3.frac (689116676317947600025278358045903113289485586246964847210391249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_37d0631599c69214
  have hBridge2 : q11EdgeS001G038082P07AtanP2 = N3.frac (780180647168225544460985851272160285260001) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_036969246f99d61e
  have hBridge3 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge10 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (780180647168225544460985851272160285260001 : Int) * (883278352031920651249 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (689116676317947600025278358045903113289485586246964847210391249 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07AtanP2 * (q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (689116676317947600025278358045903113289485586246964847210391249) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (689116676317947600025278358045903113289485586246964847210391249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (689116676317947600025278358045903113289485586246964847210391249 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P07AtanP2 * (q11EdgeS001G038082P07AtanDown ^ 2)) = q11EdgeS001G038082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07AtanDown ^ 2) 2 q11EdgeS001G038082P07AtanP2 q11EdgeS001G038082P07AtanP3 q11EdgeS001G038082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7bf1ffc606e56912 : q11EdgeS001G038082P07AtanP4 = N3.frac (608681842215831237267298249215914696309336753960529981823127855364507117588170520001) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanP4_exact : (q11EdgeS001G038082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P07AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P07AtanP4 = N3.frac (608681842215831237267298249215914696309336753960529981823127855364507117588170520001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bf1ffc606e56912
  have hBridge2 : q11EdgeS001G038082P07AtanP3 = N3.frac (689116676317947600025278358045903113289485586246964847210391249) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_37d0631599c69214
  have hBridge3 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge10 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (689116676317947600025278358045903113289485586246964847210391249 : Int) * (883278352031920651249 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (608681842215831237267298249215914696309336753960529981823127855364507117588170520001 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07AtanP3 * (q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (608681842215831237267298249215914696309336753960529981823127855364507117588170520001) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (608681842215831237267298249215914696309336753960529981823127855364507117588170520001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (608681842215831237267298249215914696309336753960529981823127855364507117588170520001 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P07AtanP3 * (q11EdgeS001G038082P07AtanDown ^ 2)) = q11EdgeS001G038082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07AtanDown ^ 2) 3 q11EdgeS001G038082P07AtanP3 q11EdgeS001G038082P07AtanP4 q11EdgeS001G038082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e09d8d04eaa531b9 : q11EdgeS001G038082P07AtanP5 = N3.frac (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanP5_exact : (q11EdgeS001G038082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P07AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P07AtanP5 = N3.frac (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e09d8d04eaa531b9
  have hBridge2 : q11EdgeS001G038082P07AtanP4 = N3.frac (608681842215831237267298249215914696309336753960529981823127855364507117588170520001) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7bf1ffc606e56912
  have hBridge3 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge10 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (608681842215831237267298249215914696309336753960529981823127855364507117588170520001 : Int) * (883278352031920651249 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07AtanP4 * (q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P07AtanP4 * (q11EdgeS001G038082P07AtanDown ^ 2)) = q11EdgeS001G038082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07AtanDown ^ 2) 4 q11EdgeS001G038082P07AtanP4 q11EdgeS001G038082P07AtanP5 q11EdgeS001G038082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ab0fa52f3265e296 : q11EdgeS001G038082P07AtanP6 = N3.frac (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanP6_exact : (q11EdgeS001G038082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P07AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P07AtanP6 = N3.frac (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ab0fa52f3265e296
  have hBridge2 : q11EdgeS001G038082P07AtanP5 = N3.frac (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_e09d8d04eaa531b9
  have hBridge3 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hInt4 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (29719999193 : Int) * (29719999193 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (883278352031920651249 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P07AtanDown ^ 2) = (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanDown) := pow_two q11EdgeS001G038082P07AtanDown
  have hBridge10 : (q11EdgeS001G038082P07AtanDown ^ 2) = N3.frac (883278352031920651249) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (537635494504152964370550575371368024334380950972710481336994124632640579588977217074776543528894900131249 : Int) * (883278352031920651249 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P07AtanP5 * (q11EdgeS001G038082P07AtanDown ^ 2)) = N3.frac (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P07AtanP5 * (q11EdgeS001G038082P07AtanDown ^ 2)) = q11EdgeS001G038082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P07AtanDown ^ 2) 5 q11EdgeS001G038082P07AtanP5 q11EdgeS001G038082P07AtanP6 q11EdgeS001G038082P07AtanP5_exact hBridge19
def q11EdgeS001G038082P07AtanSeries : QI := ⟨((248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Rat) / (45045 * 2 ^ 494)), ((248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G038082P07AtanShifted : QI := ⟨((248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Rat) / (45045 * 2 ^ 494)), ((248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Rat) / (45045 * 2 ^ 494))⟩
def q11EdgeS001G038082P07AtanPositive : QI := ⟨((64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563 : Rat) / (859165191650390625 * 2 ^ 494)), ((64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341 : Rat) / (859165191650390625 * 2 ^ 494))⟩
def q11EdgeS001G038082P07AtanValue : QI := ⟨((804344423229 : Rat) / 549755813888), ((402172211615 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_05827cd2438092fd : q11EdgeS001G038082P07AtanSeries.lo = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c94460e926be65a6 : q11EdgeS001G038082P07AtanSeries.hi = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanSeries_exact : atser q11EdgeS001G038082P07AtanRatio = q11EdgeS001G038082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P07AtanRatio q11EdgeS001G038082P07AtanDown q11EdgeS001G038082P07AtanUp q11EdgeS001G038082P07AtanH0 q11EdgeS001G038082P07AtanP6 q11EdgeS001G038082P07AtanSeries
    q11EdgeS001G038082P07AtanDown_exact q11EdgeS001G038082P07AtanUp_exact q11EdgeS001G038082P07AtanH0_exact q11EdgeS001G038082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P07AtanDown = N3.frac (29719999193) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G038082P07AtanUp = N3.frac (118879996773) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P07AtanH0 = N3.frac (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773) (((3465 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3ec97c5f7bfc7cfb
  have hBridge7 : q11EdgeS001G038082P07AtanP6 = N3.frac (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_ab0fa52f3265e296
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt10 : (0 : Int) * 274877906944 ≤ (29719999193 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 29719999193 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (29719999193 : Int) * (8499977752370301960948116096162183268750437741051670709463318780999549889884841572944200732282033338246018930275454773 : Int) * (((3465 * 2 ^ 418 : Nat) : Int) : Int) = (252619331940963328116544327892810397144381111782452396456551571634408366460740730410834496397452039861070778643249239121267998189 : Int) * 274877906944 * ((3465 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanH0) = N3.frac (252619331940963328116544327892810397144381111782452396456551571634408366460740730410834496397452039861070778643249239121267998189) (((3465 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (29719999193 : Int) * (474881793579494962644285352504495604242113630680176430624775785630206489242037193846379855647309061769725722283112283655780001 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (14113486521952982871135725822495329886947664480429143559265956834735677856696708582790393875809481808417835618085439187778168719505539193 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanP6) = N3.frac (14113486521952982871135725822495329886947664480429143559265956834735677856696708582790393875809481808417835618085439187778168719505539193) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (14113486521952982871135725822495329886947664480429143559265956834735677856696708582790393875809481808417835618085439187778168719505539193 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (14113486521952982871135725822495329886947664480429143559265956834735677856696708582790393875809481808417835618085439187778168719505539193 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanP6) / (13 : Rat)) = N3.frac (14113486521952982871135725822495329886947664480429143559265956834735677856696708582790393875809481808417835618085439187778168719505539193) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((252619331940963328116544327892810397144381111782452396456551571634408366460740730410834496397452039861070778643249239121267998189 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (14113486521952982871135725822495329886947664480429143559265956834735677856696708582790393875809481808417835618085439187778168719505539193 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanH0) - ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanP6) / (13 : Rat))) = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((252619331940963328116544327892810397144381111782452396456551571634408366460740730410834496397452039861070778643249239121267998189 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (14113486521952982871135725822495329886947664480429143559265956834735677856696708582790393875809481808417835618085439187778168719505539193 : Int) * ((3465 * 2 ^ 418 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (248135901745297597841640169699649794909634749287431031542436697488225540072939898808267100058125148099805134888744206967733360948783612384057368260584897 : Int) * ((3465 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanH0) + ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanP6) / (13 : Rat))) = N3.frac (248135901745297597841640169699649794909634749287431031542436697488225540072939898808267100058125148099805134888744206967733360948783612384057368260584897) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((118879996773 : Int) * 274877906944 - (29719999193 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge43 : (q11EdgeS001G038082P07AtanUp - q11EdgeS001G038082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((248135901745297597841640169699649794909634749287431031542436697488225540072939898808267100058125148099805134888744206967733360948783612384057368260584897 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 494 : Nat) : Int)) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanH0) + ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P07AtanUp - q11EdgeS001G038082P07AtanDown)) = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P07AtanSeries.lo = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05827cd2438092fd
  have hBridge52 : q11EdgeS001G038082P07AtanSeries.hi = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c94460e926be65a6
  have hInt53 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanH0) - ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanP6) / (13 : Rat))) = q11EdgeS001G038082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanH0) + ((q11EdgeS001G038082P07AtanDown * q11EdgeS001G038082P07AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P07AtanUp - q11EdgeS001G038082P07AtanDown)) = q11EdgeS001G038082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26c8959fc32bbbcc : q11EdgeS001G038082P07AtanShifted.lo = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_47b90575f7581710 : q11EdgeS001G038082P07AtanShifted.hi = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanShifted_exact : atanS q11EdgeS001G038082P07AtanReduced = q11EdgeS001G038082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P07AtanReduced q11EdgeS001G038082P07AtanRatio q11EdgeS001G038082P07AtanIndex q11EdgeS001G038082P07AtanSeries q11EdgeS001G038082P07AtanShifted
    q11EdgeS001G038082P07AtanIndex_exact q11EdgeS001G038082P07AtanRatio_exact q11EdgeS001G038082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P07AtanSeries.lo = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_05827cd2438092fd
  have hBridge5 : q11EdgeS001G038082P07AtanSeries.hi = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_c94460e926be65a6
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P07AtanSeries.lo) = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) + (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * 1) * (((45045 * 2 ^ 494 : Nat) : Int) : Int) = (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * 1 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P07AtanSeries.hi) = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P07AtanShifted.lo = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26c8959fc32bbbcc
  have hBridge17 : q11EdgeS001G038082P07AtanShifted.hi = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47b90575f7581710
  have hInt18 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P07AtanSeries.lo) = q11EdgeS001G038082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) = (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P07AtanSeries.hi) = q11EdgeS001G038082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_a81de9b516e43b0d : q11EdgeS001G038082P07AtanPositive.lo = N3.frac (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4d0a56407271ed57 : q11EdgeS001G038082P07AtanPositive.hi = N3.frac (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS001G038082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P07AtanPositive_exact : atanP q11EdgeS001G038082P07AtanMagnitude = q11EdgeS001G038082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P07AtanMagnitude q11EdgeS001G038082P07AtanReduced q11EdgeS001G038082P07AtanShifted q11EdgeS001G038082P07AtanPositive
    q11EdgeS001G038082P07AtanReduced_exact q11EdgeS001G038082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P07AtanMagnitude = N3.frac (199494700999628607227) (21569512146875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21569512146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21569512146874999999 rfl
  have hInt7 : (1 : Int) * 21569512146875000000 < (199494700999628607227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 177925188852753607226 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P07AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P07AtanShifted.lo = N3.frac (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_26c8959fc32bbbcc
  have hBridge24 : q11EdgeS001G038082P07AtanShifted.hi = N3.frac (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177) (((45045 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_47b90575f7581710
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (248135901747392986663137488892276629528918919799428457148334952977849842538353780199183452663323757756086829596628018026021633587824640616400468880074177 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563 : Int) * 100000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P07AtanShifted.hi) = N3.frac (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 494 : Nat) : Int) - (248135901745199791380043035528352824329684856651314484227587323523359826992075180560720191867646410670245775179811871366900028855212309674831194873977407 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) = (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341 : Int) * 200000000000000000000 * ((45045 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P07AtanShifted.lo) = N3.frac (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P07AtanPositive.lo = N3.frac (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a81de9b516e43b0d
  have hBridge46 : q11EdgeS001G038082P07AtanPositive.hi = N3.frac (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d0a56407271ed57
  have hInt47 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P07AtanShifted.hi) = q11EdgeS001G038082P07AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) = (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P07AtanShifted.lo) = q11EdgeS001G038082P07AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P07AtanValue_exact : atanI q11EdgeS001G038082P07AtanArgument = q11EdgeS001G038082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P07AtanArgument q11EdgeS001G038082P07AtanMagnitude q11EdgeS001G038082P07AtanPositive q11EdgeS001G038082P07AtanValue
    q11EdgeS001G038082P07AtanMagnitude_exact q11EdgeS001G038082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P07AtanArgument = N3.frac (199494700999628607227) (21569512146875000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (21569512146875000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 21569512146874999999 rfl
  have hInt7 : (0 : Int) * 21569512146875000000 ≤ (199494700999628607227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199494700999628607227 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P07AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P07AtanPositive.lo = N3.frac (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_a81de9b516e43b0d
  have hBridge10 : q11EdgeS001G038082P07AtanPositive.hi = N3.frac (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341) (((859165191650390625 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4d0a56407271ed57
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1608688846458 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) ≤ (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 32488540211298994162237790681292812253632355439128916529340303474080266220769424767751192036510475274441536249770727818398945765741490489034916965531384978296052645888 rfl
  have hInt13 : (64293453715077584431555535492166364276243304393337918615753765784544879680690877018373703511520073717378738869963388976584943415217561708277883443671882782410040258563 : Int) * 1099511627776 < ((1608688846458 : Int)+1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11454948366508465232319724073717555322131895603478466436425548165396255646460682219223554342394210925837965035342947596702758629406491014596908340068615021703947354111 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P07AtanPositive.lo) = N3.frac (1608688846458) 1099511627776 := root129_rdn_cert (1608688846458 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1608688846460 : Int)-1) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) < (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 34539690618394408659981349678248367087476185308362072976434646543519452336543105116405013043279349701881456909477962506175497622615307650247278947626226466087675887615 rfl
  have hInt17 : (64293453715119416312022263230235222686787908662290315213015743424311635458935969849997585693527682441054172264043889325980841744332421675883201421635491380418922041341 : Int) * 1099511627776 ≤ (1608688846460 : Int) * ((859165191650390625 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 9403797959413050734576165076762000488288065734245309989331205095957069530687001870569733335625336498398044375635712908926206772532673853384546357973773533912324112384 rfl
  have hBridge18 : (rup q11EdgeS001G038082P07AtanPositive.hi) = N3.frac (1608688846460) 1099511627776 := root129_rup_cert (1608688846460 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P07AtanValue.lo = N3.frac (804344423229) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G038082P07AtanValue.hi = N3.frac (402172211615) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1608688846458 : Int) * 549755813888 = (804344423229 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P07AtanPositive.lo) = q11EdgeS001G038082P07AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1608688846460 : Int) * 274877906944 = (402172211615 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P07AtanPositive.hi) = q11EdgeS001G038082P07AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P07 : EV := ⟨⟨((-832660699567 : Rat) / 1099511627776), ((-832660699565 : Rat) / 1099511627776)⟩, ⟨((271045279565 : Rat) / 1099511627776), ((135522639783 : Rat) / 549755813888)⟩, ⟨((804344423229 : Rat) / 549755813888), ((402172211615 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G038082P07AtU_exact : edge q11EdgeS001G038082P07U q11EdgeS001G038082Y = q11EdgeS001G038082P07 := by
  refine q11Edge082_exact q11EdgeS001G038082P07U q11EdgeS001G038082Y q11EdgeS001G038082P07LogArgument q11EdgeS001G038082P07AtanArgument q11EdgeS001G038082P07LogValue q11EdgeS001G038082P07AtanValue q11EdgeS001G038082P07
    q11EdgeS001G038082P07LogArgument_exact q11EdgeS001G038082P07AtanArgument_exact q11EdgeS001G038082P07LogValue_exact q11EdgeS001G038082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P07U = N3.frac (199494700999628607227) (156817792503428005625) := rfl
  have hBridge5 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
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
  have hInt17 : 0 < (156817792503428005625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156817792503428005624 rfl
  have hInt18 : (0 : Int) * 156817792503428005625 ≤ (199494700999628607227 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 199494700999628607227 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P07U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P07LogValue.lo = N3.frac (271045279565) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G038082P07LogValue.hi = N3.frac (135522639783) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (271045279565 : Int) * (1099511627776 : Int) = (271045279565 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.lo) = N3.frac (271045279565) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (135522639783 : Int) * (549755813888 : Int) = (135522639783 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.hi) = N3.frac (135522639783) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P07AtanValue.lo = N3.frac (804344423229) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G038082P07AtanValue.hi = N3.frac (402172211615) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((271045279565 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-828466348211 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.lo) - (1 : Rat)) = N3.frac (-828466348211) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172422986299683136524769034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (199494700999628607227 : Int) * (-828466348211 : Int) * (172422986299683136524769034240000 : Int) = (-165274646424607643496600733120897 : Int) * 156817792503428005625 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.lo) - (1 : Rat))) = N3.frac (-165274646424607643496600733120897) (172422986299683136524769034240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (804344423229 : Int) * (2155287328746039206559612928 : Int) = (433732920177727035243984375 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.lo) = N3.frac (433732920177727035243984375) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172422986299683136524769034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172422986299683136524769034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-165274646424607643496600733120897 : Int) * 2155287328746039206559612928 + (433732920177727035243984375 : Int) * 172422986299683136524769034240000) * (172422986299683136524769034240000 : Int) = (-130576012810389480677081983120897 : Int) * 172422986299683136524769034240000 * 2155287328746039206559612928 := rfl
  have hBridge57 : ((q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.lo)) = N3.frac (-130576012810389480677081983120897) (172422986299683136524769034240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((135522639783 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-414233174105 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.hi) - (1 : Rat)) = N3.frac (-414233174105) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (156817792503428005625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (17242298629968313652476903424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (199494700999628607227 : Int) * (-414233174105 : Int) * (17242298629968313652476903424000 : Int) = (-16527464642440814879560110451367 : Int) * 156817792503428005625 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.hi) - (1 : Rat))) = N3.frac (-16527464642440814879560110451367) (17242298629968313652476903424000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (402172211615 : Int) * (1077643664373019603279806464 : Int) = (216866460089133136523828125 : Int) * 250908468005484809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.hi) = N3.frac (216866460089133136523828125) (1077643664373019603279806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (17242298629968313652476903424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (17242298629968313652476903424000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-16527464642440814879560110451367 : Int) * 1077643664373019603279806464 + (216866460089133136523828125 : Int) * 17242298629968313652476903424000) * (17242298629968313652476903424000 : Int) = (-13057601281014684695178860451367 : Int) * 17242298629968313652476903424000 * 1077643664373019603279806464 := rfl
  have hBridge77 : ((q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.hi)) = N3.frac (-13057601281014684695178860451367) (17242298629968313652476903424000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172422986299683136524769034240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-832660699567 : Int) * 172422986299683136524769034240000 ≤ (-130576012810389480677081983120897 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74250825341243394317759102844928 rfl
  have hInt80 : (-130576012810389480677081983120897 : Int) * 1099511627776 < ((-832660699567 : Int)+1) * 172422986299683136524769034240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98172160958439742207009931395071 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.lo))) = N3.frac (-832660699567) 1099511627776 := root129_rdn_cert (-832660699567 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (17242298629968313652476903424000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-832660699565 : Int)-1) * 17242298629968313652476903424000 < (-13057601281014684695178860451367 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16860644129223779337980459614207 rfl
  have hInt84 : (-13057601281014684695178860451367 : Int) * 1099511627776 ≤ (-832660699565 : Int) * 17242298629968313652476903424000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 381654500744534314496443809792 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.hi))) = N3.frac (-832660699565) 1099511627776 := root129_rup_cert (-832660699565 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P07.g.lo = N3.frac (-832660699567) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-832660699567 : Int) * 1099511627776 = (-832660699567 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.lo))) = q11EdgeS001G038082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P07.g.hi = N3.frac (-832660699565) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-832660699565 : Int) * 1099511627776 = (-832660699565 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P07AtanValue.hi))) = q11EdgeS001G038082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P07.l.lo = N3.frac (271045279565) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (271045279565 : Int) * 1099511627776 = (271045279565 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.lo) = q11EdgeS001G038082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P07.l.hi = N3.frac (135522639783) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (135522639783 : Int) * 549755813888 = (135522639783 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P07LogValue.hi) = q11EdgeS001G038082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P07.a.lo = N3.frac (804344423229) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (804344423229 : Int) * 549755813888 = (804344423229 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G038082P07AtanValue.lo = q11EdgeS001G038082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P07.a.hi = N3.frac (402172211615) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (402172211615 : Int) * 274877906944 = (402172211615 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G038082P07AtanValue.hi = q11EdgeS001G038082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P07_exact : edge (q11EdgeS001G038082X - pinnedEdge 7) q11EdgeS001G038082Y = q11EdgeS001G038082P07 := by
  rw [q11EdgeS001G038082P07U_exact]
  exact q11EdgeS001G038082P07AtU_exact

end Li2Lean.P0.Q11Data
end
