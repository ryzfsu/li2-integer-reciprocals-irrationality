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
def q11EdgeS001G038082P00U : Rat := ((2693682155521024897191 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082P00LogArgument : Rat := ((7285699161644663004000304596702892119690481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082P00AtanArgument : Rat := ((2693682155521024897191 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082P00U_exact : q11EdgeS001G038082X - pinnedEdge 0 = q11EdgeS001G038082P00U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (8 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (2693682155521024897191 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 0) = N3.frac (2693682155521024897191) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P00U = N3.frac (2693682155521024897191) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2693682155521024897191 : Int) * 1254542340027424045000 = (2693682155521024897191 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 0) = q11EdgeS001G038082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P00LogArgument_exact : q11EdgeS001G038082P00U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P00LogArgument := by
  have hBridge1 : q11EdgeS001G038082P00U = N3.frac (2693682155521024897191) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2693682155521024897191 : Int) * (2693682155521024897191 : Int) * (1573876482921484851173882678244162025000000 : Int) = (7255923554972394961019679596702892119690481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082P00U * q11EdgeS001G038082P00U) = N3.frac (7255923554972394961019679596702892119690481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00U ^ 2) = (q11EdgeS001G038082P00U * q11EdgeS001G038082P00U) := pow_two q11EdgeS001G038082P00U
  have hBridge8 : (q11EdgeS001G038082P00U ^ 2) = N3.frac (7255923554972394961019679596702892119690481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt10 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (34511219435000000 : Int) * (34511219435000000 : Int) * (62955059316859394046955307129766481 : Int) = (1191024266890721719225000000000000 : Int) * 250908468005484809 * 250908468005484809 := rfl
  have hBridge14 : (q11EdgeS001G038082Y * q11EdgeS001G038082Y) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G038082Y ^ 2) = (q11EdgeS001G038082Y * q11EdgeS001G038082Y) := pow_two q11EdgeS001G038082Y
  have hBridge16 : (q11EdgeS001G038082Y ^ 2) = N3.frac (1191024266890721719225000000000000) (62955059316859394046955307129766481) := hBridge15.trans hBridge14
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (62955059316859394046955307129766481 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((7255923554972394961019679596702892119690481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (7285699161644663004000304596702892119690481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P00U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (7285699161644663004000304596702892119690481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P00LogArgument = N3.frac (7285699161644663004000304596702892119690481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (7285699161644663004000304596702892119690481 : Int) * 1573876482921484851173882678244162025000000 = (7285699161644663004000304596702892119690481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082P00U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P00AtanArgument_exact : q11EdgeS001G038082P00U / q11EdgeS001G038082Y = q11EdgeS001G038082P00AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P00U = N3.frac (2693682155521024897191) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2693682155521024897191 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (2693682155521024897191 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P00U / q11EdgeS001G038082Y) = N3.frac (2693682155521024897191) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P00AtanArgument = N3.frac (2693682155521024897191) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (2693682155521024897191 : Int) * 172556097175000000000 = (2693682155521024897191 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P00U / q11EdgeS001G038082Y) = q11EdgeS001G038082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P00LogK : Int := 2
def q11EdgeS001G038082P00LogDown : Rat := ((159056139245 : Rat) / 137438953472)
def q11EdgeS001G038082P00LogUp : Rat := ((1272449113961 : Rat) / 1099511627776)
def q11EdgeS001G038082P00LogY : Rat := ((21617185773 : Rat) / 296495092717)
theorem q11EdgeS001G038082P00LogK_exact : logRed q11EdgeS001G038082P00LogArgument = q11EdgeS001G038082P00LogK := by
  have hBridge1 : q11EdgeS001G038082P00LogArgument = N3.frac (7285699161644663004000304596702892119690481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-154937743827422563434742348160387454292079 : Int) * 7285699161644663004000304596702892119690481 + (717228958282161122411098671634571864370258 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P00LogArgument.num = (7285699161644663004000304596702892119690481 : Int) ∧ q11EdgeS001G038082P00LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-154937743827422563434742348160387454292079) (717228958282161122411098671634571864370258) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 142 ≤ 7285699161644663004000304596702892119690481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (7285699161644663004000304596702892119690481 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 7285699161644663004000304596702892119690481 = 142 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (7285699161644663004000304596702892119690481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (7285699161644663004000304596702892119690481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P00LogArgument / pow2z (2 : Int)) = N3.frac (7285699161644663004000304596702892119690481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (6295505931685939404695530712976648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295505931685939404695530712976648099999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (7285699161644663004000304596702892119690481 : Int) * 3 ≤ (4 : Int) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3324926241809768606781209061797916040928557 rfl
  have hBridge42 : (q11EdgeS001G038082P00LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (6295505931685939404695530712976648100000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6295505931685939404695530712976648099999999 rfl
  have hInt45 : (2 : Int) * 6295505931685939404695530712976648100000000 ≤ (7285699161644663004000304596702892119690481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9266085621562110202609852364155380159071443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082P00LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (142 : Int) - 140 = 2 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P00LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 7285699161644663004000304596702892119690481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082P00LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS001G038082P00LogDown_exact : rdn (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK) = q11EdgeS001G038082P00LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogArgument = N3.frac (7285699161644663004000304596702892119690481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7285699161644663004000304596702892119690481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (7285699161644663004000304596702892119690481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK) = N3.frac (7285699161644663004000304596702892119690481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295505931685939404695530712976648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1272449113960 : Int) * 6295505931685939404695530712976648100000000 ≤ (7285699161644663004000304596702892119690481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2464080336262987421509168152086309602400256 rfl
  have hInt18 : (7285699161644663004000304596702892119690481 : Int) * 1099511627776 < ((1272449113960 : Int)+1) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3831425595422951983186362560890338497599743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK)) = N3.frac (1272449113960) 1099511627776 := root129_rdn_cert (1272449113960 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P00LogDown = N3.frac (159056139245) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272449113960 : Int) * 137438953472 = (159056139245 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK)) = q11EdgeS001G038082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P00LogUp_exact : rup (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK) = q11EdgeS001G038082P00LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P00LogK = pow2z (2 : Int) := by simp only [q11EdgeS001G038082P00LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P00LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogArgument = N3.frac (7285699161644663004000304596702892119690481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6295505931685939404695530712976648100000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7285699161644663004000304596702892119690481 : Int) * 1 * (6295505931685939404695530712976648100000000 : Int) = (7285699161644663004000304596702892119690481 : Int) * 1573876482921484851173882678244162025000000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK) = N3.frac (7285699161644663004000304596702892119690481) (6295505931685939404695530712976648100000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6295505931685939404695530712976648100000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1272449113961 : Int)-1) * 6295505931685939404695530712976648100000000 < (7285699161644663004000304596702892119690481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2464080336262987421509168152086309602400255 rfl
  have hInt18 : (7285699161644663004000304596702892119690481 : Int) * 1099511627776 ≤ (1272449113961 : Int) * 6295505931685939404695530712976648100000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3831425595422951983186362560890338497599744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK)) = N3.frac (1272449113961) 1099511627776 := root129_rup_cert (1272449113961 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P00LogUp = N3.frac (1272449113961) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1272449113961 : Int) * 1099511627776 = (1272449113961 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P00LogArgument / pow2z q11EdgeS001G038082P00LogK)) = q11EdgeS001G038082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P00LogY_exact : logCoordinate q11EdgeS001G038082P00LogDown = q11EdgeS001G038082P00LogY := by
  have hBridge1 : q11EdgeS001G038082P00LogDown = N3.frac (159056139245) (137438953472) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((159056139245 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (21617185773 : Int) * 137438953472 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P00LogDown - (1 : Rat)) = N3.frac (21617185773) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((159056139245 : Int) * 1 + (1 : Int) * 137438953472) * (137438953472 : Int) = (296495092717 : Int) * 137438953472 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P00LogDown + (1 : Rat)) = N3.frac (296495092717) (137438953472) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (21617185773 : Int) * 137438953472 * (296495092717 : Int) = (21617185773 : Int) * 137438953472 * (296495092717 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P00LogDown - (1 : Rat)) / (q11EdgeS001G038082P00LogDown + (1 : Rat))) = N3.frac (21617185773) (296495092717) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P00LogDown = ((q11EdgeS001G038082P00LogDown - (1 : Rat)) / (q11EdgeS001G038082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P00LogDown = N3.frac (21617185773) (296495092717) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt23 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (21617185773 : Int) * 296495092717 = (21617185773 : Int) * 296495092717 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P00LogDown = q11EdgeS001G038082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P00LogH0 : Rat := ((2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548 : Rat) / 2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865)
def q11EdgeS001G038082P00LogH1 : Rat := ((23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881 : Rat) / 68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355)
def q11EdgeS001G038082P00LogH2 : Rat := ((52510781082193160518526821954306062705749305800062226341734878528250208 : Rat) / 261556663111993255552079672610982869211234354305459637519476826031123065)
def q11EdgeS001G038082P00LogH3 : Rat := ((85361565829018238306831140243180094073986188711 : Rat) / 595060008632384131041811571702536606827842661917)
def q11EdgeS001G038082P00LogH4 : Rat := ((971208464544586233330740 : Rat) / 8703024660520980217766811)
def q11EdgeS001G038082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P00LogP1 : Rat := ((467302720744393607529 : Rat) / 87909340005262426442089)
def q11EdgeS001G038082P00LogP2 : Rat := ((218371832815112715651950200690038885485841 : Rat) / 7728052060160832870672877554578397491270683921)
def q11EdgeS001G038082P00LogP3 : Rat := ((102045751608442025542704320161916241149215611889615699840496889 : Rat) / 679367956135047417018388760028526933016193128066128928622017729950969)
def q11EdgeS001G038082P00LogP4 : Rat := ((47686257367031538671231618612399932833106621449081882413325937718941589090611477281 : Rat) / 59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241)
def q11EdgeS001G038082P00LogP5 : Rat := ((22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649 : Rat) / 5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449)
def q11EdgeS001G038082P00LogP6 : Rat := ((10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321 : Rat) / 461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961)
theorem q11EdgeS001G038082P00LogH6_exact : hsum (q11EdgeS001G038082P00LogY ^ 2) 6 0 = q11EdgeS001G038082P00LogH6 := by
  have hBridge1 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt2 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge6 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge8 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P00LogH5_exact : hsum (q11EdgeS001G038082P00LogY ^ 2) 5 1 = q11EdgeS001G038082P00LogH5 := by
  have hBridge1 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt2 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge6 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge8 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P00LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467302720744393607529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 87909340005262426442089 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH6)) = q11EdgeS001G038082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 5 0 q11EdgeS001G038082P00LogH6 q11EdgeS001G038082P00LogH5 q11EdgeS001G038082P00LogH6_exact hBridge32
theorem q11EdgeS001G038082P00LogH4_exact : hsum (q11EdgeS001G038082P00LogY ^ 2) 4 2 = q11EdgeS001G038082P00LogH4 := by
  have hBridge1 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt2 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge6 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge8 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogH4 = N3.frac (971208464544586233330740) (8703024660520980217766811) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P00LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (967002740057886690862979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467302720744393607529 : Int) * (1 : Int) * (967002740057886690862979 : Int) = (467302720744393607529 : Int) * 87909340005262426442089 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH5) = N3.frac (467302720744393607529) (967002740057886690862979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (967002740057886690862979 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (8703024660520980217766811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 967002740057886690862979 + (467302720744393607529 : Int) * 9) * (8703024660520980217766811 : Int) = (971208464544586233330740 : Int) * 9 * 967002740057886690862979 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH5)) = N3.frac (971208464544586233330740) (8703024660520980217766811) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (8703024660520980217766811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (8703024660520980217766811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (971208464544586233330740 : Int) * 8703024660520980217766811 = (971208464544586233330740 : Int) * 8703024660520980217766811 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH5)) = q11EdgeS001G038082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 4 1 q11EdgeS001G038082P00LogH5 q11EdgeS001G038082P00LogH4 q11EdgeS001G038082P00LogH5_exact hBridge32
theorem q11EdgeS001G038082P00LogH3_exact : hsum (q11EdgeS001G038082P00LogY ^ 2) 3 3 = q11EdgeS001G038082P00LogH3 := by
  have hBridge1 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt2 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge6 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge8 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogH3 = N3.frac (85361565829018238306831140243180094073986188711) (595060008632384131041811571702536606827842661917) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P00LogH4 = N3.frac (971208464544586233330740) (8703024660520980217766811) := rfl
  have hInt19 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8703024660520980217766811 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (85008572661769161577401653100362372403977523131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467302720744393607529 : Int) * (971208464544586233330740 : Int) * (85008572661769161577401653100362372403977523131 : Int) = (50427595321296675632783877545388810001237940 : Int) * 87909340005262426442089 * 8703024660520980217766811 := rfl
  have hBridge23 : ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH4) = N3.frac (50427595321296675632783877545388810001237940) (85008572661769161577401653100362372403977523131) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (85008572661769161577401653100362372403977523131 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (595060008632384131041811571702536606827842661917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 85008572661769161577401653100362372403977523131 + (50427595321296675632783877545388810001237940 : Int) * 7) * (595060008632384131041811571702536606827842661917 : Int) = (85361565829018238306831140243180094073986188711 : Int) * 7 * 85008572661769161577401653100362372403977523131 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH4)) = N3.frac (85361565829018238306831140243180094073986188711) (595060008632384131041811571702536606827842661917) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (595060008632384131041811571702536606827842661917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (595060008632384131041811571702536606827842661917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (85361565829018238306831140243180094073986188711 : Int) * 595060008632384131041811571702536606827842661917 = (85361565829018238306831140243180094073986188711 : Int) * 595060008632384131041811571702536606827842661917 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH4)) = q11EdgeS001G038082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 3 2 q11EdgeS001G038082P00LogH4 q11EdgeS001G038082P00LogH3 q11EdgeS001G038082P00LogH4_exact hBridge32
theorem q11EdgeS001G038082P00LogH2_exact : hsum (q11EdgeS001G038082P00LogY ^ 2) 2 4 = q11EdgeS001G038082P00LogH2 := by
  have hBridge1 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt2 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge6 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge8 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogH2 = N3.frac (52510781082193160518526821954306062705749305800062226341734878528250208) (261556663111993255552079672610982869211234354305459637519476826031123065) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P00LogH3 = N3.frac (85361565829018238306831140243180094073986188711) (595060008632384131041811571702536606827842661917) := rfl
  have hInt19 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (595060008632384131041811571702536606827842661917 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52311332622398651110415934522196573842246870861091927503895365206224613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467302720744393607529 : Int) * (85361565829018238306831140243180094073986188711 : Int) * (52311332622398651110415934522196573842246870861091927503895365206224613 : Int) = (39889691958901881622177486421897772700486987794059767567902664405119 : Int) * 87909340005262426442089 * 595060008632384131041811571702536606827842661917 := rfl
  have hBridge23 : ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH3) = N3.frac (39889691958901881622177486421897772700486987794059767567902664405119) (52311332622398651110415934522196573842246870861091927503895365206224613) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52311332622398651110415934522196573842246870861091927503895365206224613 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (261556663111993255552079672610982869211234354305459637519476826031123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52311332622398651110415934522196573842246870861091927503895365206224613 + (39889691958901881622177486421897772700486987794059767567902664405119 : Int) * 5) * (261556663111993255552079672610982869211234354305459637519476826031123065 : Int) = (52510781082193160518526821954306062705749305800062226341734878528250208 : Int) * 5 * 52311332622398651110415934522196573842246870861091927503895365206224613 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH3)) = N3.frac (52510781082193160518526821954306062705749305800062226341734878528250208) (261556663111993255552079672610982869211234354305459637519476826031123065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (261556663111993255552079672610982869211234354305459637519476826031123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (261556663111993255552079672610982869211234354305459637519476826031123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52510781082193160518526821954306062705749305800062226341734878528250208 : Int) * 261556663111993255552079672610982869211234354305459637519476826031123065 = (52510781082193160518526821954306062705749305800062226341734878528250208 : Int) * 261556663111993255552079672610982869211234354305459637519476826031123065 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH3)) = q11EdgeS001G038082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 2 3 q11EdgeS001G038082P00LogH3 q11EdgeS001G038082P00LogH2 q11EdgeS001G038082P00LogH3_exact hBridge32
theorem q11EdgeS001G038082P00LogH1_exact : hsum (q11EdgeS001G038082P00LogY ^ 2) 1 5 = q11EdgeS001G038082P00LogH1 := by
  have hBridge1 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt2 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge6 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge8 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogH1 = N3.frac (23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881) (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P00LogH2 = N3.frac (52510781082193160518526821954306062705749305800062226341734878528250208) (261556663111993255552079672610982869211234354305459637519476826031123065) := rfl
  have hInt19 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (261556663111993255552079672610982869211234354305459637519476826031123065 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (22993273628154095880099777505007475560648807193727719955892092120670264149978749369728854682785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467302720744393607529 : Int) * (52510781082193160518526821954306062705749305800062226341734878528250208 : Int) * (22993273628154095880099777505007475560648807193727719955892092120670264149978749369728854682785 : Int) = (24538430868122097239643527713799292050000578251809667092344082514328277639094534473064616032 : Int) * 87909340005262426442089 * 261556663111993255552079672610982869211234354305459637519476826031123065 := rfl
  have hBridge23 : ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH2) = N3.frac (24538430868122097239643527713799292050000578251809667092344082514328277639094534473064616032) (22993273628154095880099777505007475560648807193727719955892092120670264149978749369728854682785) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (22993273628154095880099777505007475560648807193727719955892092120670264149978749369728854682785 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 22993273628154095880099777505007475560648807193727719955892092120670264149978749369728854682785 + (24538430868122097239643527713799292050000578251809667092344082514328277639094534473064616032 : Int) * 3) * (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 : Int) = (23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881 : Int) * 3 * 22993273628154095880099777505007475560648807193727719955892092120670264149978749369728854682785 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH2)) = N3.frac (23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881) (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881 : Int) * 68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 = (23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881 : Int) * 68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH2)) = q11EdgeS001G038082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 1 4 q11EdgeS001G038082P00LogH2 q11EdgeS001G038082P00LogH1 q11EdgeS001G038082P00LogH2_exact hBridge32
theorem q11EdgeS001G038082P00LogH0_exact : hsum (q11EdgeS001G038082P00LogY ^ 2) 0 6 = q11EdgeS001G038082P00LogH0 := by
  have hBridge1 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt2 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge6 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge8 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P00LogH0 = N3.frac (2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548) (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P00LogH1 = N3.frac (23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881) (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355) := rfl
  have hInt19 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (467302720744393607529 : Int) * (23066888920758462171818708088148873436798808928483148957169124368213248982896032973148048530881 : Int) * (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) = (3593073317259712831367367569137458891553713978092122313831413843799110528524291010637879347999102243342958716867683 : Int) * 87909340005262426442089 * 68979820884462287640299332515022426681946421581183159867676276362010792449936248109186564048355 := rfl
  have hBridge23 : ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH1) = N3.frac (3593073317259712831367367569137458891553713978092122313831413843799110528524291010637879347999102243342958716867683) (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 + (3593073317259712831367367569137458891553713978092122313831413843799110528524291010637879347999102243342958716867683 : Int) * 1) * (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) = (2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548 : Int) * 1 * 2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH1)) = N3.frac (2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548) (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548 : Int) * 2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 = (2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548 : Int) * 2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P00LogY ^ 2) * q11EdgeS001G038082P00LogH1)) = q11EdgeS001G038082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 0 5 q11EdgeS001G038082P00LogH1 q11EdgeS001G038082P00LogH0 q11EdgeS001G038082P00LogH1_exact hBridge32
theorem q11EdgeS001G038082P00LogP0_exact : (q11EdgeS001G038082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P00LogP0 := by
  have hBridge1 : q11EdgeS001G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P00LogP1_exact : (q11EdgeS001G038082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P00LogP1 := by
  have hBridge1 : q11EdgeS001G038082P00LogP1 = N3.frac (467302720744393607529) (87909340005262426442089) := rfl
  have hBridge2 : q11EdgeS001G038082P00LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt4 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge8 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge10 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (467302720744393607529 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 1 * 87909340005262426442089 := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogP0 * (q11EdgeS001G038082P00LogY ^ 2)) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (467302720744393607529 : Int) * 87909340005262426442089 = (467302720744393607529 : Int) * 87909340005262426442089 := rfl
  have hBridge19 : (q11EdgeS001G038082P00LogP0 * (q11EdgeS001G038082P00LogY ^ 2)) = q11EdgeS001G038082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 0 q11EdgeS001G038082P00LogP0 q11EdgeS001G038082P00LogP1 q11EdgeS001G038082P00LogP0_exact hBridge19
theorem q11EdgeS001G038082P00LogP2_exact : (q11EdgeS001G038082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P00LogP2 := by
  have hBridge1 : q11EdgeS001G038082P00LogP2 = N3.frac (218371832815112715651950200690038885485841) (7728052060160832870672877554578397491270683921) := rfl
  have hBridge2 : q11EdgeS001G038082P00LogP1 = N3.frac (467302720744393607529) (87909340005262426442089) := rfl
  have hBridge3 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt4 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge8 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge10 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge9.trans hBridge8
  have hInt11 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (7728052060160832870672877554578397491270683921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (467302720744393607529 : Int) * (467302720744393607529 : Int) * (7728052060160832870672877554578397491270683921 : Int) = (218371832815112715651950200690038885485841 : Int) * 87909340005262426442089 * 87909340005262426442089 := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogP1 * (q11EdgeS001G038082P00LogY ^ 2)) = N3.frac (218371832815112715651950200690038885485841) (7728052060160832870672877554578397491270683921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (7728052060160832870672877554578397491270683921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (7728052060160832870672877554578397491270683921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (218371832815112715651950200690038885485841 : Int) * 7728052060160832870672877554578397491270683921 = (218371832815112715651950200690038885485841 : Int) * 7728052060160832870672877554578397491270683921 := rfl
  have hBridge19 : (q11EdgeS001G038082P00LogP1 * (q11EdgeS001G038082P00LogY ^ 2)) = q11EdgeS001G038082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 1 q11EdgeS001G038082P00LogP1 q11EdgeS001G038082P00LogP2 q11EdgeS001G038082P00LogP1_exact hBridge19
theorem q11EdgeS001G038082P00LogP3_exact : (q11EdgeS001G038082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P00LogP3 := by
  have hBridge1 : q11EdgeS001G038082P00LogP3 = N3.frac (102045751608442025542704320161916241149215611889615699840496889) (679367956135047417018388760028526933016193128066128928622017729950969) := rfl
  have hBridge2 : q11EdgeS001G038082P00LogP2 = N3.frac (218371832815112715651950200690038885485841) (7728052060160832870672877554578397491270683921) := rfl
  have hBridge3 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt4 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge8 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge10 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge9.trans hBridge8
  have hInt11 : (7728052060160832870672877554578397491270683921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (679367956135047417018388760028526933016193128066128928622017729950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (218371832815112715651950200690038885485841 : Int) * (467302720744393607529 : Int) * (679367956135047417018388760028526933016193128066128928622017729950969 : Int) = (102045751608442025542704320161916241149215611889615699840496889 : Int) * 7728052060160832870672877554578397491270683921 * 87909340005262426442089 := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogP2 * (q11EdgeS001G038082P00LogY ^ 2)) = N3.frac (102045751608442025542704320161916241149215611889615699840496889) (679367956135047417018388760028526933016193128066128928622017729950969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (679367956135047417018388760028526933016193128066128928622017729950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (679367956135047417018388760028526933016193128066128928622017729950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (102045751608442025542704320161916241149215611889615699840496889 : Int) * 679367956135047417018388760028526933016193128066128928622017729950969 = (102045751608442025542704320161916241149215611889615699840496889 : Int) * 679367956135047417018388760028526933016193128066128928622017729950969 := rfl
  have hBridge19 : (q11EdgeS001G038082P00LogP2 * (q11EdgeS001G038082P00LogY ^ 2)) = q11EdgeS001G038082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 2 q11EdgeS001G038082P00LogP2 q11EdgeS001G038082P00LogP3 q11EdgeS001G038082P00LogP2_exact hBridge19
theorem q11EdgeS001G038082P00LogP4_exact : (q11EdgeS001G038082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P00LogP4 := by
  have hBridge1 : q11EdgeS001G038082P00LogP4 = N3.frac (47686257367031538671231618612399932833106621449081882413325937718941589090611477281) (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241) := rfl
  have hBridge2 : q11EdgeS001G038082P00LogP3 = N3.frac (102045751608442025542704320161916241149215611889615699840496889) (679367956135047417018388760028526933016193128066128928622017729950969) := rfl
  have hBridge3 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt4 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge8 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge10 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge9.trans hBridge8
  have hInt11 : (679367956135047417018388760028526933016193128066128928622017729950969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (102045751608442025542704320161916241149215611889615699840496889 : Int) * (467302720744393607529 : Int) * (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 : Int) = (47686257367031538671231618612399932833106621449081882413325937718941589090611477281 : Int) * 679367956135047417018388760028526933016193128066128928622017729950969 * 87909340005262426442089 := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogP3 * (q11EdgeS001G038082P00LogY ^ 2)) = N3.frac (47686257367031538671231618612399932833106621449081882413325937718941589090611477281) (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (47686257367031538671231618612399932833106621449081882413325937718941589090611477281 : Int) * 59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 = (47686257367031538671231618612399932833106621449081882413325937718941589090611477281 : Int) * 59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 := rfl
  have hBridge19 : (q11EdgeS001G038082P00LogP3 * (q11EdgeS001G038082P00LogY ^ 2)) = q11EdgeS001G038082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 3 q11EdgeS001G038082P00LogP3 q11EdgeS001G038082P00LogP4 q11EdgeS001G038082P00LogP3_exact hBridge19
theorem q11EdgeS001G038082P00LogP5_exact : (q11EdgeS001G038082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P00LogP5 := by
  have hBridge1 : q11EdgeS001G038082P00LogP5 = N3.frac (22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649) (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449) := rfl
  have hBridge2 : q11EdgeS001G038082P00LogP4 = N3.frac (47686257367031538671231618612399932833106621449081882413325937718941589090611477281) (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241) := rfl
  have hBridge3 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt4 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge8 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge10 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge9.trans hBridge8
  have hInt11 : (59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (47686257367031538671231618612399932833106621449081882413325937718941589090611477281 : Int) * (467302720744393607529 : Int) * (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 : Int) = (22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649 : Int) * 59722788644556093195064357155863572884802096607084986898421018495247439350594154207087934241 * 87909340005262426442089 := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogP4 * (q11EdgeS001G038082P00LogY ^ 2)) = N3.frac (22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649) (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649 : Int) * 5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 = (22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649 : Int) * 5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 := rfl
  have hBridge19 : (q11EdgeS001G038082P00LogP4 * (q11EdgeS001G038082P00LogY ^ 2)) = q11EdgeS001G038082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 4 q11EdgeS001G038082P00LogP4 q11EdgeS001G038082P00LogP5 q11EdgeS001G038082P00LogP4_exact hBridge19
theorem q11EdgeS001G038082P00LogP6_exact : (q11EdgeS001G038082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P00LogP6 := by
  have hBridge1 : q11EdgeS001G038082P00LogP6 = N3.frac (10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321) (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961) := rfl
  have hBridge2 : q11EdgeS001G038082P00LogP5 = N3.frac (22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649) (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449) := rfl
  have hBridge3 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hInt4 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge8 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge10 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge9.trans hBridge8
  have hInt11 : (5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (22283917809731221497852681228974890009142277427319836579246406977181875545074772575421732357735614048649 : Int) * (467302720744393607529 : Int) * (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 : Int) = (10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321 : Int) * 5250190933016707527915003547467532251627957452425529153257748684238500429612681351020758628701918908693426426669449 * 87909340005262426442089 := rfl
  have hBridge15 : (q11EdgeS001G038082P00LogP5 * (q11EdgeS001G038082P00LogY ^ 2)) = N3.frac (10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321) (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321 : Int) * 461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 = (10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321 : Int) * 461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 := rfl
  have hBridge19 : (q11EdgeS001G038082P00LogP5 * (q11EdgeS001G038082P00LogY ^ 2)) = q11EdgeS001G038082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00LogY ^ 2) 5 q11EdgeS001G038082P00LogP5 q11EdgeS001G038082P00LogP6 q11EdgeS001G038082P00LogP5_exact hBridge19
def q11EdgeS001G038082P00LogPositive : QI := ⟨((842430269949 : Rat) / 549755813888), ((421215134975 : Rat) / 274877906944)⟩
theorem q11EdgeS001G038082P00LogPositive_exact : logPos q11EdgeS001G038082P00LogArgument q11EdgeS001G038082P00LogK = q11EdgeS001G038082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P00LogArgument q11EdgeS001G038082P00LogK q11EdgeS001G038082P00LogDown q11EdgeS001G038082P00LogUp q11EdgeS001G038082P00LogY q11EdgeS001G038082P00LogH0 q11EdgeS001G038082P00LogP6 q11EdgeS001G038082P00LogPositive
    q11EdgeS001G038082P00LogDown_exact q11EdgeS001G038082P00LogUp_exact q11EdgeS001G038082P00LogY_exact q11EdgeS001G038082P00LogH0_exact q11EdgeS001G038082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P00LogDown = N3.frac (159056139245) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G038082P00LogUp = N3.frac (1272449113961) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P00LogY = N3.frac (21617185773) (296495092717) := rfl
  have hBridge7 : q11EdgeS001G038082P00LogH0 = N3.frac (2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548) (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865) := rfl
  have hBridge8 : q11EdgeS001G038082P00LogP6 = N3.frac (10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321) (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt11 : (0 : Int) * 137438953472 < (159056139245 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159056139244 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (296495092717 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 296495092716 rfl
  have hInt15 : (0 : Int) * 296495092717 ≤ (21617185773 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21617185773 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS001G038082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (21617185773 : Int) * (2024916582528692111078643733344137375768317333161920846318064657275621775929406611153629951398237882090312132984605548 : Int) * (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 : Int) = (43772997939351023467906592996582492192416424398577176424378986742152691994350162446962392502672669401992346942284099080242468604 : Int) * 296495092717 * 2021323509211432398247276365774999916876763619183828724004233243431822665400882320142992072050238779846969174267737865 := rfl
  have hBridge21 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0) = N3.frac (43772997939351023467906592996582492192416424398577176424378986742152691994350162446962392502672669401992346942284099080242468604) (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (43772997939351023467906592996582492192416424398577176424378986742152691994350162446962392502672669401992346942284099080242468604 : Int) * (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 : Int) = (87545995878702046935813185993164984384832848797154352848757973484305383988700324893924785005345338803984693884568198160484937208 : Int) * 1 * 599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) = N3.frac (87545995878702046935813185993164984384832848797154352848757973484305383988700324893924785005345338803984693884568198160484937208) (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (136844588166133698394376725085516056088577804998005836185423281482497617376598039591434697323777470938348827692714657548993328540163717550367555347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (21617185773 : Int) * (10413335421331848243134588290243225219994890765242561628590899783592036158870656150828493883349283074165414536555842418678321 : Int) * (136844588166133698394376725085516056088577804998005836185423281482497617376598039591434697323777470938348827692714657548993328540163717550367555347037 : Int) = (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133 : Int) * 296495092717 * 461540819823111711343962577471248286436029044363989038228137486582486294568934606126662578046858200535580865226272201435820597363144038961 := rfl
  have hBridge31 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) = N3.frac (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133) (136844588166133698394376725085516056088577804998005836185423281482497617376598039591434697323777470938348827692714657548993328540163717550367555347037) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (296495092717 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (21617185773 : Int) * (21617185773 : Int) * (87909340005262426442089 : Int) = (467302720744393607529 : Int) * 296495092717 * 296495092717 := rfl
  have hBridge36 : (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) = N3.frac (467302720744393607529) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS001G038082P00LogY ^ 2) = (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogY) := pow_two q11EdgeS001G038082P00LogY
  have hBridge38 : (q11EdgeS001G038082P00LogY ^ 2) = N3.frac (467302720744393607529) (87909340005262426442089) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 87909340005262426442089 - (467302720744393607529 : Int) * 1) * (87909340005262426442089 : Int) = (87442037284518032834560 : Int) * 1 * 87909340005262426442089 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2)) = N3.frac (87442037284518032834560) (87909340005262426442089) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (136844588166133698394376725085516056088577804998005836185423281482497617376598039591434697323777470938348827692714657548993328540163717550367555347037 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (87909340005262426442089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (136117158653349820350288000902261747708082413783131788876859290503121701867838155109405396464196235542283448941614412655759955236882081958433631764480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (87442037284518032834560 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133 : Int) * 87909340005262426442089 * (136117158653349820350288000902261747708082413783131788876859290503121701867838155109405396464196235542283448941614412655759955236882081958433631764480 : Int) = (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133 : Int) * 136844588166133698394376725085516056088577804998005836185423281482497617376598039591434697323777470938348827692714657548993328540163717550367555347037 * (87442037284518032834560 : Int) := rfl
  have hBridge49 : ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))) = N3.frac (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133) (136117158653349820350288000902261747708082413783131788876859290503121701867838155109405396464196235542283448941614412655759955236882081958433631764480) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (136117158653349820350288000902261747708082413783131788876859290503121701867838155109405396464196235542283448941614412655759955236882081958433631764480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133 : Int) * (68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 : Int) = (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133 : Int) * 1 * 136117158653349820350288000902261747708082413783131788876859290503121701867838155109405396464196235542283448941614412655759955236882081958433631764480 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2)))) = N3.frac (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133) (68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS001G038082P00LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS001G038082P00LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS001G038082P00LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS001G038082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((1272449113961 : Int) * 137438953472 - (159056139245 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge70 : (q11EdgeS001G038082P00LogUp - q11EdgeS001G038082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1272449113960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (159056139245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 137438953472 * (1272449113960 : Int) = (1 : Int) * 1099511627776 * (159056139245 : Int) := rfl
  have hBridge76 : ((q11EdgeS001G038082P00LogUp - q11EdgeS001G038082P00LogDown) / q11EdgeS001G038082P00LogDown) = N3.frac (1) (1272449113960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((87545995878702046935813185993164984384832848797154352848757973484305383988700324893924785005345338803984693884568198160484937208 : Int) * 68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 - (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133 : Int) * 599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205) * (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) = (765520023573555309769305065510226657212897322942825838601038310662367790836154034821979504080104807690509282118643226629241527859127477903720161241607 : Int) * 599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 * 68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) = N3.frac (765520023573555309769305065510226657212897322942825838601038310662367790836154034821979504080104807690509282118643226629241527859127477903720161241607) (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS001G038082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((765520023573555309769305065510226657212897322942825838601038310662367790836154034821979504080104807690509282118643226629241527859127477903720161241607 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480) * (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 : Int) = (765839608101498598432327942838443859861900557979950252213857503341667804296073602829230524189545208700641238852973203391960537109135410845125119424923870723857982807 : Int) * 5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) + ((q11EdgeS001G038082P00LogK : Rat) * L2.lo)) = N3.frac (765839608101498598432327942838443859861900557979950252213857503341667804296073602829230524189545208700641238852973203391960537109135410845125119424923870723857982807) (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((87545995878702046935813185993164984384832848797154352848757973484305383988700324893924785005345338803984693884568198160484937208 : Int) * 68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 + (225107006319491790553284066912058242935308347783090586131650908839134542889640315890864660138155643660598302968282345153082910184727133 : Int) * 599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205) * (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) = (765520023573589976248278267245971862959201779912237876086596906612632065076115261541584508688752000848170558087766958767898643340281052671888609220089 : Int) * 599312501274695452474703874363181405915043322332801777390682939011811892446336671484402511100331491312716076395953868865026629205 * 68058579326674910175144000451130873854041206891565894438429645251560850933919077554702698232098117771141724470807206327879977618441040979216815882240 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) = N3.frac (765520023573589976248278267245971862959201779912237876086596906612632065076115261541584508688752000848170558087766958767898643340281052671888609220089) (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1272449113960 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((765520023573589976248278267245971862959201779912237876086596906612632065076115261541584508688752000848170558087766958767898643340281052671888609220089 : Int) * 1272449113960 + (1 : Int) * 5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480) * (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) = (765520023577708420397172307695153903611480751056110535324745018711741913777172692958801925391201608143012479255682196619185138401880991888855958787577 : Int) * 5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 * 1272449113960 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) + ((q11EdgeS001G038082P00LogUp - q11EdgeS001G038082P00LogDown) / q11EdgeS001G038082P00LogDown)) = N3.frac (765520023577708420397172307695153903611480751056110535324745018711741913777172692958801925391201608143012479255682196619185138401880991888855958787577) (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS001G038082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((765520023577708420397172307695153903611480751056110535324745018711741913777172692958801925391201608143012479255682196619185138401880991888855958787577 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480) * (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 : Int) = (765839608101894669927226573305022837691409873869571877284165144743976770998013836394137864463871565435482338846181333286856036921381525934506271968870129298419997353 : Int) * 5240510608153968083486088034737077286761172930650573871759082684370185521911768971712107763871555068377912784252154887246758276619960155399694822932480 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) + ((q11EdgeS001G038082P00LogUp - q11EdgeS001G038082P00LogDown) / q11EdgeS001G038082P00LogDown)) + ((q11EdgeS001G038082P00LogK : Rat) * L2.hi)) = N3.frac (765839608101894669927226573305022837691409873869571877284165144743976770998013836394137864463871565435482338846181333286856036921381525934506271968870129298419997353) (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1684860539898 : Int) * 499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 ≤ (765839608101498598432327942838443859861900557979950252213857503341667804296073602829230524189545208700641238852973203391960537109135410845125119424923870723857982807 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 332546625679051578058524225482804618529031042930006907901774922312968656822746291774610499623012066575925860908789224944872730480565897368670220467682074776391647232 rfl
  have hInt114 : (765839608101498598432327942838443859861900557979950252213857503341667804296073602829230524189545208700641238852973203391960537109135410845125119424923870723857982807 : Int) * 1099511627776 < ((1684860539898 : Int)+1) * 499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 167227411506042118868173318113184350011272466844255889621636130807662134070023423697811886915641790500519984146996420277481994081121586933821427532317925223608352767 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) + ((q11EdgeS001G038082P00LogK : Rat) * L2.lo))) = N3.frac (1684860539898) 1099511627776 := root129_rdn_cert (1684860539898 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1684860539900 : Int)-1) * 499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 < (765839608101894669927226573305022837691409873869571877284165144743976770998013836394137864463871565435482338846181333286856036921381525934506271968870129298419997353 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 268257802565624745553184961272818971142782058940069353722387132523226290346877631937482988469156475738133460946402371702346386576585179155492712449360154506641276927 rfl
  have hInt118 : (765839608101894669927226573305022837691409873869571877284165144743976770998013836394137864463871565435482338846181333286856036921381525934506271968870129298419997353 : Int) * 1099511627776 ≤ (1684860539900 : Int) * 499774037185093696926697543595988968540303509774262797523411053120630790892769715472422386538653857076445845055785645222354724561687484302491648000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 231516234619468951373512582323169997397521450834193443801023920597404500545892083534939398069497381338312384109383273520008337985102305146998935550639845493358723072 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) + ((q11EdgeS001G038082P00LogUp - q11EdgeS001G038082P00LogDown) / q11EdgeS001G038082P00LogDown)) + ((q11EdgeS001G038082P00LogK : Rat) * L2.hi))) = N3.frac (1684860539900) 1099511627776 := root129_rup_cert (1684860539900 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS001G038082P00LogPositive.lo = N3.frac (842430269949) (549755813888) := rfl
  have hBridge121 : q11EdgeS001G038082P00LogPositive.hi = N3.frac (421215134975) (274877906944) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1684860539898 : Int) * 549755813888 = (842430269949 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) - ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) + ((q11EdgeS001G038082P00LogK : Rat) * L2.lo))) = q11EdgeS001G038082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1684860539900 : Int) * 274877906944 = (421215134975 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogH0)) + ((2 : Rat) * ((q11EdgeS001G038082P00LogY * q11EdgeS001G038082P00LogP6) / ((1 : Rat) - (q11EdgeS001G038082P00LogY ^ 2))))) + ((q11EdgeS001G038082P00LogUp - q11EdgeS001G038082P00LogDown) / q11EdgeS001G038082P00LogDown)) + ((q11EdgeS001G038082P00LogK : Rat) * L2.hi))) = q11EdgeS001G038082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS001G038082P00LogValue : QI := ⟨((842430269949 : Rat) / 549755813888), ((421215134975 : Rat) / 274877906944)⟩
theorem q11EdgeS001G038082P00LogValue_exact : logI q11EdgeS001G038082P00LogArgument = q11EdgeS001G038082P00LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P00LogArgument q11EdgeS001G038082P00LogK q11EdgeS001G038082P00LogPositive q11EdgeS001G038082P00LogValue q11EdgeS001G038082P00LogK_exact q11EdgeS001G038082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P00LogArgument = N3.frac (7285699161644663004000304596702892119690481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (7285699161644663004000304596702892119690481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7285699161644663004000304596702892119690480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P00LogPositive.lo = N3.frac (842430269949) (549755813888) := rfl
  have hBridge10 : q11EdgeS001G038082P00LogPositive.hi = N3.frac (421215134975) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G038082P00LogValue.lo = N3.frac (842430269949) (549755813888) := rfl
  have hBridge12 : q11EdgeS001G038082P00LogValue.hi = N3.frac (421215134975) (274877906944) := rfl
  have hInt13 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (842430269949 : Int) * 549755813888 = (842430269949 : Int) * 549755813888 := rfl
  have hBridge16 : q11EdgeS001G038082P00LogPositive.lo = q11EdgeS001G038082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (421215134975 : Int) * 274877906944 = (421215134975 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G038082P00LogPositive.hi = q11EdgeS001G038082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P00AtanMagnitude : Rat := ((2693682155521024897191 : Rat) / 172556097175000000000)
def q11EdgeS001G038082P00AtanReduced : Rat := ((172556097175000000000 : Rat) / 2693682155521024897191)
def q11EdgeS001G038082P00AtanRatio : Rat := ((172556097175000000000 : Rat) / 2693682155521024897191)
def q11EdgeS001G038082P00AtanDown : Rat := ((70434232523 : Rat) / 1099511627776)
def q11EdgeS001G038082P00AtanUp : Rat := ((17608558131 : Rat) / 274877906944)
def q11EdgeS001G038082P00AtanIndex : Nat := 0
theorem q11EdgeS001G038082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P00AtanArgument = q11EdgeS001G038082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P00AtanArgument = N3.frac (2693682155521024897191) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (2693682155521024897191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693682155521024897191 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P00AtanMagnitude = N3.frac (2693682155521024897191) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2693682155521024897191 : Int) * 172556097175000000000 = (2693682155521024897191 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082P00AtanArgument = q11EdgeS001G038082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P00AtanMagnitude = q11EdgeS001G038082P00AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P00AtanMagnitude = N3.frac (2693682155521024897191) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (2693682155521024897191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521126058346024897190 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (2693682155521024897191 : Int) = (172556097175000000000 : Int) * 1 * (2693682155521024897191 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P00AtanMagnitude) = N3.frac (172556097175000000000) (2693682155521024897191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P00AtanReduced = N3.frac (172556097175000000000) (2693682155521024897191) := rfl
  have hInt14 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 2693682155521024897191 = (172556097175000000000 : Int) * 2693682155521024897191 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P00AtanMagnitude) = q11EdgeS001G038082P00AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P00AtanIndex_exact : atIdx q11EdgeS001G038082P00AtanReduced = q11EdgeS001G038082P00AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P00AtanReduced = N3.frac (172556097175000000000) (2693682155521024897191) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (2693682155521024897191 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2693682155521024897190 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 2693682155521024897191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1313233378121024897190 rfl
  have hBridge13 : q11EdgeS001G038082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P00AtanIndex]
theorem q11EdgeS001G038082P00AtanRatio_exact : (q11EdgeS001G038082P00AtanReduced - (q11EdgeS001G038082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P00AtanReduced * ((q11EdgeS001G038082P00AtanIndex : Rat) / 4)) = q11EdgeS001G038082P00AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P00AtanReduced = N3.frac (172556097175000000000) (2693682155521024897191) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 2693682155521024897191) * (2693682155521024897191 : Int) = (172556097175000000000 : Int) * 2693682155521024897191 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P00AtanReduced - ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (2693682155521024897191) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 2693682155521024897191 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P00AtanReduced * ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P00AtanReduced * ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (2693682155521024897191 : Int) = (172556097175000000000 : Int) * 2693682155521024897191 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P00AtanReduced - ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P00AtanReduced * ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (2693682155521024897191) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P00AtanRatio = N3.frac (172556097175000000000) (2693682155521024897191) := rfl
  have hInt35 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (2693682155521024897191 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 2693682155521024897191 = (172556097175000000000 : Int) * 2693682155521024897191 := rfl
  have hBridge38 : ((q11EdgeS001G038082P00AtanReduced - ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P00AtanReduced * ((q11EdgeS001G038082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P00AtanDown_exact : rdn q11EdgeS001G038082P00AtanRatio = q11EdgeS001G038082P00AtanDown := by
  have hBridge1 : q11EdgeS001G038082P00AtanRatio = N3.frac (172556097175000000000) (2693682155521024897191) := rfl
  have hInt2 : 0 < (2693682155521024897191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (70434232523 : Int) * 2693682155521024897191 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2534169308776936457107 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((70434232523 : Int)+1) * 2693682155521024897191 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 159512846744088440083 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P00AtanRatio) = N3.frac (70434232523) 1099511627776 := root129_rdn_cert (70434232523 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70434232523 : Int) * 1099511627776 = (70434232523 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P00AtanRatio) = q11EdgeS001G038082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P00AtanUp_exact : rup q11EdgeS001G038082P00AtanRatio = q11EdgeS001G038082P00AtanUp := by
  have hBridge1 : q11EdgeS001G038082P00AtanRatio = N3.frac (172556097175000000000) (2693682155521024897191) := rfl
  have hInt2 : 0 < (2693682155521024897191 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((70434232524 : Int)-1) * 2693682155521024897191 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2534169308776936457106 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (70434232524 : Int) * 2693682155521024897191 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 159512846744088440084 rfl
  have hBridge5 : (rup q11EdgeS001G038082P00AtanRatio) = N3.frac (70434232524) 1099511627776 := root129_rup_cert (70434232524 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P00AtanUp = N3.frac (17608558131) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (70434232524 : Int) * 274877906944 = (17608558131 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P00AtanRatio) = q11EdgeS001G038082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P00AtanH0 : Rat := ((8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS001G038082P00AtanH1 : Rat := ((2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS001G038082P00AtanH2 : Rat := ((1220847443844327640561815111880262699157171072028953942430770103799690630413 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS001G038082P00AtanH3 : Rat := ((144228408331775998610754208179983838594033759107599 : Rat) / (693 * 2 ^ 160))
def q11EdgeS001G038082P00AtanH4 : Rat := ((13253535185760984643258175 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P00AtanP1 : Rat := ((4960981111104030945529 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082P00AtanP2 : Rat := ((24611333584730985432468500243065657765089841 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082P00AtanP3 : Rat := ((122096361032930677050441593259991259962195863121923968126862270889 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082P00AtanP4 : Rat := ((605717740818907337703587867811029132471370375330349572291195789792779318743538801405281 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082P00AtanP5 : Rat := ((3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082P00AtanP6 : Rat := ((14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082P00AtanH6_exact : hsum (-q11EdgeS001G038082P00AtanDown ^ 2) 6 0 = q11EdgeS001G038082P00AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge8 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (-4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P00AtanH5_exact : hsum (-q11EdgeS001G038082P00AtanDown ^ 2) 5 1 = q11EdgeS001G038082P00AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge8 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (-4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P00AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-4960981111104030945529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH6)) = q11EdgeS001G038082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P00AtanDown ^ 2) 5 0 q11EdgeS001G038082P00AtanH6 q11EdgeS001G038082P00AtanH5 q11EdgeS001G038082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_31a02cab3190cb4b : q11EdgeS001G038082P00AtanH4 = N3.frac (13253535185760984643258175) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanH4_exact : hsum (-q11EdgeS001G038082P00AtanDown ^ 2) 4 2 = q11EdgeS001G038082P00AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge8 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (-4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P00AtanH4 = N3.frac (13253535185760984643258175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31a02cab3190cb4b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P00AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-4960981111104030945529 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-4960981111104030945529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH5) = N3.frac (-4960981111104030945529) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-4960981111104030945529 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13253535185760984643258175 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH5)) = N3.frac (13253535185760984643258175) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13253535185760984643258175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13253535185760984643258175 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH5)) = q11EdgeS001G038082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P00AtanDown ^ 2) 4 1 q11EdgeS001G038082P00AtanH5 q11EdgeS001G038082P00AtanH4 q11EdgeS001G038082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_e93df8826fa6d520 : q11EdgeS001G038082P00AtanH3 = N3.frac (144228408331775998610754208179983838594033759107599) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanH3_exact : hsum (-q11EdgeS001G038082P00AtanDown ^ 2) 3 3 = q11EdgeS001G038082P00AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge8 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (-4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P00AtanH3 = N3.frac (144228408331775998610754208179983838594033759107599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e93df8826fa6d520
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P00AtanH4 = N3.frac (13253535185760984643258175) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_31a02cab3190cb4b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-4960981111104030945529 : Int) * (13253535185760984643258175 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-65750537711912898772941465561168621700508949575 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH4) = N3.frac (-65750537711912898772941465561168621700508949575) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-65750537711912898772941465561168621700508949575 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144228408331775998610754208179983838594033759107599 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH4)) = N3.frac (144228408331775998610754208179983838594033759107599) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144228408331775998610754208179983838594033759107599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144228408331775998610754208179983838594033759107599 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH4)) = q11EdgeS001G038082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P00AtanDown ^ 2) 3 2 q11EdgeS001G038082P00AtanH4 q11EdgeS001G038082P00AtanH3 q11EdgeS001G038082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_9ec794cdb32074ba : q11EdgeS001G038082P00AtanH2 = N3.frac (1220847443844327640561815111880262699157171072028953942430770103799690630413) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanH2_exact : hsum (-q11EdgeS001G038082P00AtanDown ^ 2) 2 4 = q11EdgeS001G038082P00AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge8 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (-4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P00AtanH2 = N3.frac (1220847443844327640561815111880262699157171072028953942430770103799690630413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ec794cdb32074ba
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P00AtanH3 = N3.frac (144228408331775998610754208179983838594033759107599) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e93df8826fa6d520
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-4960981111104030945529 : Int) * (144228408331775998610754208179983838594033759107599 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-715514409418539967882011226915966462255053701169999109500598739218974871 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH3) = N3.frac (-715514409418539967882011226915966462255053701169999109500598739218974871) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-715514409418539967882011226915966462255053701169999109500598739218974871 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1220847443844327640561815111880262699157171072028953942430770103799690630413 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH3)) = N3.frac (1220847443844327640561815111880262699157171072028953942430770103799690630413) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1220847443844327640561815111880262699157171072028953942430770103799690630413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1220847443844327640561815111880262699157171072028953942430770103799690630413 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH3)) = q11EdgeS001G038082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P00AtanDown ^ 2) 2 3 q11EdgeS001G038082P00AtanH3 q11EdgeS001G038082P00AtanH2 q11EdgeS001G038082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_f736c7b79702f633 : q11EdgeS001G038082P00AtanH1 = N3.frac (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanH1_exact : hsum (-q11EdgeS001G038082P00AtanDown ^ 2) 1 5 = q11EdgeS001G038082P00AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge8 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (-4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P00AtanH1 = N3.frac (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f736c7b79702f633
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P00AtanH2 = N3.frac (1220847443844327640561815111880262699157171072028953942430770103799690630413) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9ec794cdb32074ba
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4960981111104030945529 : Int) * (1220847443844327640561815111880262699157171072028953942430770103799690630413 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-6056601108451348563252150333043250223097985958157491131492010553229639791644482420742546473773477 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH2) = N3.frac (-6056601108451348563252150333043250223097985958157491131492010553229639791644482420742546473773477) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-6056601108451348563252150333043250223097985958157491131492010553229639791644482420742546473773477 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH2)) = N3.frac (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH2)) = q11EdgeS001G038082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P00AtanDown ^ 2) 1 4 q11EdgeS001G038082P00AtanH2 q11EdgeS001G038082P00AtanH1 q11EdgeS001G038082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_36b414ef39339133 : q11EdgeS001G038082P00AtanH0 = N3.frac (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanH0_exact : hsum (-q11EdgeS001G038082P00AtanDown ^ 2) 0 6 = q11EdgeS001G038082P00AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge8 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (-4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P00AtanH0 = N3.frac (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36b414ef39339133
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P00AtanH1 = N3.frac (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f736c7b79702f633
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-4960981111104030945529 : Int) * (2461008425380199796602997920292789442143025737363776458157341046481434143484995352855778663937971803 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-12209016312579045217800652274700355367855857505635589352055986886355666692137511589930986180774852635114624674272630918787 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH1) = N3.frac (-12209016312579045217800652274700355367855857505635589352055986886355666692137511589930986180774852635114624674272630918787) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-12209016312579045217800652274700355367855857505635589352055986886355666692137511589930986180774852635114624674272630918787 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH1)) = N3.frac (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P00AtanDown ^ 2)) * q11EdgeS001G038082P00AtanH1)) = q11EdgeS001G038082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P00AtanDown ^ 2) 0 5 q11EdgeS001G038082P00AtanH1 q11EdgeS001G038082P00AtanH0 q11EdgeS001G038082P00AtanH1_exact hBridge33
theorem q11EdgeS001G038082P00AtanP0_exact : (q11EdgeS001G038082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P00AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_288393c18ed1fbfa : q11EdgeS001G038082P00AtanP1 = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanP1_exact : (q11EdgeS001G038082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P00AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P00AtanP1 = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_288393c18ed1fbfa
  have hBridge2 : q11EdgeS001G038082P00AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge10 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (4960981111104030945529 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00AtanP0 * (q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4960981111104030945529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (4960981111104030945529 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P00AtanP0 * (q11EdgeS001G038082P00AtanDown ^ 2)) = q11EdgeS001G038082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00AtanDown ^ 2) 0 q11EdgeS001G038082P00AtanP0 q11EdgeS001G038082P00AtanP1 q11EdgeS001G038082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_673d4d6f90f7047b : q11EdgeS001G038082P00AtanP2 = N3.frac (24611333584730985432468500243065657765089841) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanP2_exact : (q11EdgeS001G038082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P00AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P00AtanP2 = N3.frac (24611333584730985432468500243065657765089841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_673d4d6f90f7047b
  have hBridge2 : q11EdgeS001G038082P00AtanP1 = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_288393c18ed1fbfa
  have hBridge3 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge10 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4960981111104030945529 : Int) * (4960981111104030945529 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (24611333584730985432468500243065657765089841 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00AtanP1 * (q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (24611333584730985432468500243065657765089841) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (24611333584730985432468500243065657765089841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (24611333584730985432468500243065657765089841 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P00AtanP1 * (q11EdgeS001G038082P00AtanDown ^ 2)) = q11EdgeS001G038082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00AtanDown ^ 2) 1 q11EdgeS001G038082P00AtanP1 q11EdgeS001G038082P00AtanP2 q11EdgeS001G038082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_271ec5465beb0438 : q11EdgeS001G038082P00AtanP3 = N3.frac (122096361032930677050441593259991259962195863121923968126862270889) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanP3_exact : (q11EdgeS001G038082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P00AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P00AtanP3 = N3.frac (122096361032930677050441593259991259962195863121923968126862270889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_271ec5465beb0438
  have hBridge2 : q11EdgeS001G038082P00AtanP2 = N3.frac (24611333584730985432468500243065657765089841) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_673d4d6f90f7047b
  have hBridge3 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge10 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (24611333584730985432468500243065657765089841 : Int) * (4960981111104030945529 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (122096361032930677050441593259991259962195863121923968126862270889 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00AtanP2 * (q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (122096361032930677050441593259991259962195863121923968126862270889) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122096361032930677050441593259991259962195863121923968126862270889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (122096361032930677050441593259991259962195863121923968126862270889 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P00AtanP2 * (q11EdgeS001G038082P00AtanDown ^ 2)) = q11EdgeS001G038082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00AtanDown ^ 2) 2 q11EdgeS001G038082P00AtanP2 q11EdgeS001G038082P00AtanP3 q11EdgeS001G038082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_7579d16b2c1d6f02 : q11EdgeS001G038082P00AtanP4 = N3.frac (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanP4_exact : (q11EdgeS001G038082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P00AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P00AtanP4 = N3.frac (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7579d16b2c1d6f02
  have hBridge2 : q11EdgeS001G038082P00AtanP3 = N3.frac (122096361032930677050441593259991259962195863121923968126862270889) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_271ec5465beb0438
  have hBridge3 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge10 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122096361032930677050441593259991259962195863121923968126862270889 : Int) * (4960981111104030945529 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00AtanP3 * (q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P00AtanP3 * (q11EdgeS001G038082P00AtanDown ^ 2)) = q11EdgeS001G038082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00AtanDown ^ 2) 3 q11EdgeS001G038082P00AtanP3 q11EdgeS001G038082P00AtanP4 q11EdgeS001G038082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_ca4b42f607af5ce3 : q11EdgeS001G038082P00AtanP5 = N3.frac (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanP5_exact : (q11EdgeS001G038082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P00AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P00AtanP5 = N3.frac (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca4b42f607af5ce3
  have hBridge2 : q11EdgeS001G038082P00AtanP4 = N3.frac (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_7579d16b2c1d6f02
  have hBridge3 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge10 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (605717740818907337703587867811029132471370375330349572291195789792779318743538801405281 : Int) * (4960981111104030945529 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00AtanP4 * (q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P00AtanP4 * (q11EdgeS001G038082P00AtanDown ^ 2)) = q11EdgeS001G038082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00AtanDown ^ 2) 4 q11EdgeS001G038082P00AtanP4 q11EdgeS001G038082P00AtanP5 q11EdgeS001G038082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_a9778878df3bfa11 : q11EdgeS001G038082P00AtanP6 = N3.frac (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanP6_exact : (q11EdgeS001G038082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P00AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P00AtanP6 = N3.frac (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9778878df3bfa11
  have hBridge2 : q11EdgeS001G038082P00AtanP5 = N3.frac (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_ca4b42f607af5ce3
  have hBridge3 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (70434232523 : Int) * (70434232523 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (4960981111104030945529 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P00AtanDown ^ 2) = (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanDown) := pow_two q11EdgeS001G038082P00AtanDown
  have hBridge10 : (q11EdgeS001G038082P00AtanDown ^ 2) = N3.frac (4960981111104030945529) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3004954270863206363307878218241220801085299604444405869831527186500258641412351006572906110416881736363938649 : Int) * (4960981111104030945529 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P00AtanP5 * (q11EdgeS001G038082P00AtanDown ^ 2)) = N3.frac (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P00AtanP5 * (q11EdgeS001G038082P00AtanDown ^ 2)) = q11EdgeS001G038082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P00AtanDown ^ 2) 5 q11EdgeS001G038082P00AtanP5 q11EdgeS001G038082P00AtanP6 q11EdgeS001G038082P00AtanP5_exact hBridge19
def q11EdgeS001G038082P00AtanSeries : QI := ⟨((9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Rat) / (45045 * 2 ^ 520)), ((9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082P00AtanShifted : QI := ⟨((9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Rat) / (45045 * 2 ^ 520)), ((9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS001G038082P00AtanPositive : QI := ⟨((4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057 : Rat) / (859165191650390625 * 2 ^ 520)), ((4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS001G038082P00AtanValue : QI := ⟨((828385351205 : Rat) / 549755813888), ((414192675603 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_5977466dc663e41b : q11EdgeS001G038082P00AtanSeries.lo = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_62d997e8f0fa637a : q11EdgeS001G038082P00AtanSeries.hi = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanSeries_exact : atser q11EdgeS001G038082P00AtanRatio = q11EdgeS001G038082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P00AtanRatio q11EdgeS001G038082P00AtanDown q11EdgeS001G038082P00AtanUp q11EdgeS001G038082P00AtanH0 q11EdgeS001G038082P00AtanP6 q11EdgeS001G038082P00AtanSeries
    q11EdgeS001G038082P00AtanDown_exact q11EdgeS001G038082P00AtanUp_exact q11EdgeS001G038082P00AtanH0_exact q11EdgeS001G038082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P00AtanDown = N3.frac (70434232523) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P00AtanUp = N3.frac (17608558131) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G038082P00AtanH0 = N3.frac (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_36b414ef39339133
  have hBridge7 : q11EdgeS001G038082P00AtanP6 = N3.frac (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_a9778878df3bfa11
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (70434232523 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 70434232523 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (70434232523 : Int) * (8935286811258559217939959278715735789184574714647623882606178683526988343596217227801790162934902733290289866211297433629053 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (629350068923880574230348124890215499394459244016357114556931644632025926738766582246209748491810995228956529294797084489741878730290719 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanH0) = N3.frac (629350068923880574230348124890215499394459244016357114556931644632025926738766582246209748491810995228956529294797084489741878730290719) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (70434232523 : Int) * (14907521377483752667334693451174600098942877652764635717084332357863968785806886736579203889347244946162391342649570879114016850321 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (1049999827043283892025673265204957130840481451089564805888508708894003625063136242578944296348509813227438488345902042205686187064049401189883 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanP6) = N3.frac (1049999827043283892025673265204957130840481451089564805888508708894003625063136242578944296348509813227438488345902042205686187064049401189883) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1049999827043283892025673265204957130840481451089564805888508708894003625063136242578944296348509813227438488345902042205686187064049401189883 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (1049999827043283892025673265204957130840481451089564805888508708894003625063136242578944296348509813227438488345902042205686187064049401189883 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanP6) / (13 : Rat)) = N3.frac (1049999827043283892025673265204957130840481451089564805888508708894003625063136242578944296348509813227438488345902042205686187064049401189883) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((629350068923880574230348124890215499394459244016357114556931644632025926738766582246209748491810995228956529294797084489741878730290719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (1049999827043283892025673265204957130840481451089564805888508708894003625063136242578944296348509813227438488345902042205686187064049401189883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanH0) - ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanP6) / (13 : Rat))) = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((629350068923880574230348124890215499394459244016357114556931644632025926738766582246209748491810995228956529294797084489741878730290719 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (1049999827043283892025673265204957130840481451089564805888508708894003625063136242578944296348509813227438488345902042205686187064049401189883 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9890888122678237547455857531293973566531452365150926701475684033172696633909334456026426649554347124944210979061313564586046317899247829519749656521187625091667 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanH0) + ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanP6) / (13 : Rat))) = N3.frac (9890888122678237547455857531293973566531452365150926701475684033172696633909334456026426649554347124944210979061313564586046317899247829519749656521187625091667) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((17608558131 : Int) * 1099511627776 - (70434232523 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082P00AtanUp - q11EdgeS001G038082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((9890888122678237547455857531293973566531452365150926701475684033172696633909334456026426649554347124944210979061313564586046317899247829519749656521187625091667 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanH0) + ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P00AtanUp - q11EdgeS001G038082P00AtanDown)) = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P00AtanSeries.lo = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5977466dc663e41b
  have hBridge52 : q11EdgeS001G038082P00AtanSeries.hi = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62d997e8f0fa637a
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanH0) - ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanP6) / (13 : Rat))) = q11EdgeS001G038082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanH0) + ((q11EdgeS001G038082P00AtanDown * q11EdgeS001G038082P00AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P00AtanUp - q11EdgeS001G038082P00AtanDown)) = q11EdgeS001G038082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b8d5464011cdee31 : q11EdgeS001G038082P00AtanShifted.lo = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0518249deaf5b340 : q11EdgeS001G038082P00AtanShifted.hi = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanShifted_exact : atanS q11EdgeS001G038082P00AtanReduced = q11EdgeS001G038082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P00AtanReduced q11EdgeS001G038082P00AtanRatio q11EdgeS001G038082P00AtanIndex q11EdgeS001G038082P00AtanSeries q11EdgeS001G038082P00AtanShifted
    q11EdgeS001G038082P00AtanIndex_exact q11EdgeS001G038082P00AtanRatio_exact q11EdgeS001G038082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P00AtanSeries.lo = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5977466dc663e41b
  have hBridge5 : q11EdgeS001G038082P00AtanSeries.hi = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_62d997e8f0fa637a
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P00AtanSeries.lo) = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P00AtanSeries.hi) = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P00AtanShifted.lo = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8d5464011cdee31
  have hBridge17 : q11EdgeS001G038082P00AtanShifted.hi = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0518249deaf5b340
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P00AtanSeries.lo) = q11EdgeS001G038082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P00AtanSeries.hi) = q11EdgeS001G038082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_bdd4d0a91640ca1c : q11EdgeS001G038082P00AtanPositive.lo = N3.frac (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_23a3ad18d117fff2 : q11EdgeS001G038082P00AtanPositive.hi = N3.frac (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P00AtanPositive_exact : atanP q11EdgeS001G038082P00AtanMagnitude = q11EdgeS001G038082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P00AtanMagnitude q11EdgeS001G038082P00AtanReduced q11EdgeS001G038082P00AtanShifted q11EdgeS001G038082P00AtanPositive
    q11EdgeS001G038082P00AtanReduced_exact q11EdgeS001G038082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P00AtanMagnitude = N3.frac (2693682155521024897191) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (2693682155521024897191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2521126058346024897190 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P00AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P00AtanShifted.lo = N3.frac (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8d5464011cdee31
  have hBridge24 : q11EdgeS001G038082P00AtanShifted.hi = N3.frac (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0518249deaf5b340
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9890888122818856710904841401356557613747485541393372304812027658663147359155659326001562991912666313356705974902207968698410079227573283584223197332809466069587 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P00AtanShifted.hi) = N3.frac (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (9890888122678230270957056121336601828615724494798009976939227982488591826543981820581304962020186052860237283888307898437322080798095344114473302658837379202477 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P00AtanShifted.lo) = N3.frac (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P00AtanPositive.lo = N3.frac (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdd4d0a91640ca1c
  have hBridge46 : q11EdgeS001G038082P00AtanPositive.hi = N3.frac (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23a3ad18d117fff2
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P00AtanShifted.hi) = q11EdgeS001G038082P00AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P00AtanShifted.lo) = q11EdgeS001G038082P00AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P00AtanValue_exact : atanI q11EdgeS001G038082P00AtanArgument = q11EdgeS001G038082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P00AtanArgument q11EdgeS001G038082P00AtanMagnitude q11EdgeS001G038082P00AtanPositive q11EdgeS001G038082P00AtanValue
    q11EdgeS001G038082P00AtanMagnitude_exact q11EdgeS001G038082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P00AtanArgument = N3.frac (2693682155521024897191) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (2693682155521024897191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693682155521024897191 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P00AtanPositive.lo = N3.frac (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bdd4d0a91640ca1c
  have hBridge10 : q11EdgeS001G038082P00AtanPositive.hi = N3.frac (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_23a3ad18d117fff2
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1656770702410 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2589541755644208526423385554025598122222116591587000314126707547167747428213015803916449773038179004055314459477679477179274930605266723276477323704038733760112748749737951232 rfl
  have hInt13 : (4443620876308499976683206827506433923911760022766522711159236235638952535467302663323510225491350259425510986710987855807201290494374601996455559744447173512123135222063968057 : Int) * 1099511627776 < ((1656770702410 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 359455843009425684271497043846385954009856227693196754718789646350059508967955502577888253138228051121919354252839390792928895816921427325266346801230104639887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P00AtanPositive.lo) = N3.frac (1656770702410) 1099511627776 := root129_rdn_cert (1656770702410 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1656770702412 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2589694371096638021388468588256100036182920965160619645682211975968270310967112082180633068950370048293887340054427783589792198997721191385412010733415687865878453218101428223 rfl
  have hInt17 : (4443620876311182213177668789377035846360112080229823715980108617972935833063797557765454157292819085770308510944765629117547298400259365286774149804635279618279551023320780999 : Int) * 1099511627776 ≤ (1656770702412 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 359303227556996189306414009615884040049051854119577423163285217549536626213859224313704957226037006883346473676091084382411627424466959216331659771853150534121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS001G038082P00AtanPositive.hi) = N3.frac (1656770702412) 1099511627776 := root129_rup_cert (1656770702412 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P00AtanValue.lo = N3.frac (828385351205) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G038082P00AtanValue.hi = N3.frac (414192675603) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1656770702410 : Int) * 549755813888 = (828385351205 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P00AtanPositive.lo) = q11EdgeS001G038082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1656770702412 : Int) * 274877906944 = (414192675603 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P00AtanPositive.hi) = q11EdgeS001G038082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P00 : EV := ⟨⟨((-324109889959 : Rat) / 1099511627776), ((-324109889955 : Rat) / 1099511627776)⟩, ⟨((842430269949 : Rat) / 1099511627776), ((421215134975 : Rat) / 549755813888)⟩, ⟨((828385351205 : Rat) / 549755813888), ((414192675603 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G038082P00AtU_exact : edge q11EdgeS001G038082P00U q11EdgeS001G038082Y = q11EdgeS001G038082P00 := by
  refine q11Edge082_exact q11EdgeS001G038082P00U q11EdgeS001G038082Y q11EdgeS001G038082P00LogArgument q11EdgeS001G038082P00AtanArgument q11EdgeS001G038082P00LogValue q11EdgeS001G038082P00AtanValue q11EdgeS001G038082P00
    q11EdgeS001G038082P00LogArgument_exact q11EdgeS001G038082P00AtanArgument_exact q11EdgeS001G038082P00LogValue_exact q11EdgeS001G038082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P00U = N3.frac (2693682155521024897191) (1254542340027424045000) := rfl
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
  have hInt17 : 0 < (1254542340027424045000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1254542340027424044999 rfl
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (2693682155521024897191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2693682155521024897191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P00LogValue.lo = N3.frac (842430269949) (549755813888) := rfl
  have hBridge25 : q11EdgeS001G038082P00LogValue.hi = N3.frac (421215134975) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (842430269949 : Int) * (1099511627776 : Int) = (842430269949 : Int) * 2 * 549755813888 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.lo) = N3.frac (842430269949) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (421215134975 : Int) * (549755813888 : Int) = (421215134975 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.hi) = N3.frac (421215134975) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P00AtanValue.lo = N3.frac (828385351205) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G038082P00AtanValue.hi = N3.frac (414192675603) (274877906944) := rfl
  have hInt38 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((842430269949 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-257081357827 : Int) * 1099511627776 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.lo) - (1 : Rat)) = N3.frac (-257081357827) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2693682155521024897191 : Int) * (-257081357827 : Int) * (1379383890397465092198152273920000 : Int) = (-692495466095705265216535358163957 : Int) * 1254542340027424045000 * 1099511627776 := rfl
  have hBridge47 : (q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.lo) - (1 : Rat))) = N3.frac (-692495466095705265216535358163957) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (828385351205 : Int) * (2155287328746039206559612928 : Int) = (446696697377739010455859375 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.lo) = N3.frac (446696697377739010455859375) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (1379383890397465092198152273920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-692495466095705265216535358163957 : Int) * 2155287328746039206559612928 + (446696697377739010455859375 : Int) * 1379383890397465092198152273920000) * (1379383890397465092198152273920000 : Int) = (-406609579773952298524785358163957 : Int) * 1379383890397465092198152273920000 * 2155287328746039206559612928 := rfl
  have hBridge57 : ((q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.lo)) = N3.frac (-406609579773952298524785358163957) (1379383890397465092198152273920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((421215134975 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-128540678913 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.hi) - (1 : Rat)) = N3.frac (-128540678913) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (689691945198732546099076136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2693682155521024897191 : Int) * (-128540678913 : Int) * (689691945198732546099076136960000 : Int) = (-346247733046505791530507166633383 : Int) * 1254542340027424045000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.hi) - (1 : Rat))) = N3.frac (-346247733046505791530507166633383) (689691945198732546099076136960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (414192675603 : Int) * (1077643664373019603279806464 : Int) = (223348348689139124129765625 : Int) * 250908468005484809 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.hi) = N3.frac (223348348689139124129765625) (1077643664373019603279806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (689691945198732546099076136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (689691945198732546099076136960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-346247733046505791530507166633383 : Int) * 1077643664373019603279806464 + (223348348689139124129765625 : Int) * 689691945198732546099076136960000) * (689691945198732546099076136960000 : Int) = (-203304789885456752087457166633383 : Int) * 689691945198732546099076136960000 * 1077643664373019603279806464 := rfl
  have hBridge77 : ((q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.hi)) = N3.frac (-203304789885456752087457166633383) (689691945198732546099076136960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1379383890397465092198152273920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-324109889959 : Int) * 1379383890397465092198152273920000 ≤ (-406609579773952298524785358163957 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1366109928923490287473293806010368 rfl
  have hInt80 : (-406609579773952298524785358163957 : Int) * 1099511627776 < ((-324109889959 : Int)+1) * 1379383890397465092198152273920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13273961473974804724858467909631 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.lo))) = N3.frac (-324109889959) 1099511627776 := root129_rdn_cert (-324109889959 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (689691945198732546099076136960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-324109889955 : Int)-1) * 689691945198732546099076136960000 < (-203304789885456752087457166633383 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 284573989917148625623368222113791 rfl
  have hInt84 : (-203304789885456752087457166633383 : Int) * 1099511627776 ≤ (-324109889955 : Int) * 689691945198732546099076136960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 405117955281583920475707914846208 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.hi))) = N3.frac (-324109889955) 1099511627776 := root129_rup_cert (-324109889955 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P00.g.lo = N3.frac (-324109889959) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-324109889959 : Int) * 1099511627776 = (-324109889959 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.lo))) = q11EdgeS001G038082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P00.g.hi = N3.frac (-324109889955) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-324109889955 : Int) * 1099511627776 = (-324109889955 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P00AtanValue.hi))) = q11EdgeS001G038082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P00.l.lo = N3.frac (842430269949) (1099511627776) := rfl
  have hInt97 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (842430269949 : Int) * 1099511627776 = (842430269949 : Int) * 1099511627776 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.lo) = q11EdgeS001G038082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P00.l.hi = N3.frac (421215134975) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (421215134975 : Int) * 549755813888 = (421215134975 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P00LogValue.hi) = q11EdgeS001G038082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P00.a.lo = N3.frac (828385351205) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (828385351205 : Int) * 549755813888 = (828385351205 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G038082P00AtanValue.lo = q11EdgeS001G038082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P00.a.hi = N3.frac (414192675603) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (414192675603 : Int) * 274877906944 = (414192675603 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G038082P00AtanValue.hi = q11EdgeS001G038082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P00_exact : edge (q11EdgeS001G038082X - pinnedEdge 0) q11EdgeS001G038082Y = q11EdgeS001G038082P00 := by
  rw [q11EdgeS001G038082P00U_exact]
  exact q11EdgeS001G038082P00AtU_exact

end Li2Lean.P0.Q11Data
end
