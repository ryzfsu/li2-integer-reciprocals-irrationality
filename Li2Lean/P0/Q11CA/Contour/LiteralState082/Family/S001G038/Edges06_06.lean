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
def q11EdgeS001G038082P06U : Rat := ((1752775400500456863441 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082P06LogArgument : Rat := ((3101997211271805001232170374965203722360481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082P06AtanArgument : Rat := ((1752775400500456863441 : Rat) / 172556097175000000000)
theorem q11EdgeS001G038082P06U_exact : q11EdgeS001G038082X - pinnedEdge 6 = q11EdgeS001G038082P06U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (32 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (1752775400500456863441 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 6) = N3.frac (1752775400500456863441) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P06U = N3.frac (1752775400500456863441) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1752775400500456863441 : Int) * 1254542340027424045000 = (1752775400500456863441 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 6) = q11EdgeS001G038082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P06LogArgument_exact : q11EdgeS001G038082P06U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P06LogArgument := by
  have hBridge1 : q11EdgeS001G038082P06U = N3.frac (1752775400500456863441) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1752775400500456863441 : Int) * (1752775400500456863441 : Int) * (1573876482921484851173882678244162025000000 : Int) = (3072221604599536958251545374965203722360481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082P06U * q11EdgeS001G038082P06U) = N3.frac (3072221604599536958251545374965203722360481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06U ^ 2) = (q11EdgeS001G038082P06U * q11EdgeS001G038082P06U) := pow_two q11EdgeS001G038082P06U
  have hBridge8 : (q11EdgeS001G038082P06U ^ 2) = N3.frac (3072221604599536958251545374965203722360481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((3072221604599536958251545374965203722360481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (3101997211271805001232170374965203722360481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P06U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (3101997211271805001232170374965203722360481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P06LogArgument = N3.frac (3101997211271805001232170374965203722360481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (3101997211271805001232170374965203722360481 : Int) * 1573876482921484851173882678244162025000000 = (3101997211271805001232170374965203722360481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082P06U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P06AtanArgument_exact : q11EdgeS001G038082P06U / q11EdgeS001G038082Y = q11EdgeS001G038082P06AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P06U = N3.frac (1752775400500456863441) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1752775400500456863441 : Int) * 250908468005484809 * (172556097175000000000 : Int) = (1752775400500456863441 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P06U / q11EdgeS001G038082Y) = N3.frac (1752775400500456863441) (172556097175000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P06AtanArgument = N3.frac (1752775400500456863441) (172556097175000000000) := rfl
  have hInt10 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1752775400500456863441 : Int) * 172556097175000000000 = (1752775400500456863441 : Int) * 172556097175000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P06U / q11EdgeS001G038082Y) = q11EdgeS001G038082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P06LogK : Int := 1
def q11EdgeS001G038082P06LogDown : Rat := ((1083529120655 : Rat) / 1099511627776)
def q11EdgeS001G038082P06LogUp : Rat := ((67720570041 : Rat) / 68719476736)
def q11EdgeS001G038082P06LogY : Rat := ((-15982507121 : Rat) / 2183040748431)
theorem q11EdgeS001G038082P06LogK_exact : logRed q11EdgeS001G038082P06LogArgument = q11EdgeS001G038082P06LogK := by
  have hBridge1 : q11EdgeS001G038082P06LogArgument = N3.frac (3101997211271805001232170374965203722360481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-449614291788346016362239532437980087762079 : Int) * 3101997211271805001232170374965203722360481 + (886157391898061506075887192812241717700264 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P06LogArgument.num = (3101997211271805001232170374965203722360481 : Int) ∧ q11EdgeS001G038082P06LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-449614291788346016362239532437980087762079) (886157391898061506075887192812241717700264) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 3101997211271805001232170374965203722360481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (3101997211271805001232170374965203722360481 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 3101997211271805001232170374965203722360481 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3147752965842969702347765356488324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (3101997211271805001232170374965203722360481 : Int) * 1 * (3147752965842969702347765356488324050000000 : Int) = (3101997211271805001232170374965203722360481 : Int) * 1573876482921484851173882678244162025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P06LogArgument / pow2z (1 : Int)) = N3.frac (3101997211271805001232170374965203722360481) (3147752965842969702347765356488324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3147752965842969702347765356488324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3147752965842969702347765356488324049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (3101997211271805001232170374965203722360481 : Int) * 3 ≤ (4 : Int) * 3147752965842969702347765356488324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3285020229556463805694550301057685032918557 rfl
  have hBridge42 : (q11EdgeS001G038082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (3147752965842969702347765356488324050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3147752965842969702347765356488324049999999 rfl
  have hInt45 : (2 : Int) * 3147752965842969702347765356488324050000000 ≤ (3101997211271805001232170374965203722360481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3010485702129475599000980411918963067081443 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G038082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 3101997211271805001232170374965203722360481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G038082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G038082P06LogDown_exact : rdn (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK) = q11EdgeS001G038082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogArgument = N3.frac (3101997211271805001232170374965203722360481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3147752965842969702347765356488324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3101997211271805001232170374965203722360481 : Int) * 1 * (3147752965842969702347765356488324050000000 : Int) = (3101997211271805001232170374965203722360481 : Int) * 1573876482921484851173882678244162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK) = N3.frac (3101997211271805001232170374965203722360481) (3147752965842969702347765356488324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3147752965842969702347765356488324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1083529120655 : Int) * 3147752965842969702347765356488324050000000 ≤ (3101997211271805001232170374965203722360481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3073679679760048955289067460838580614320256 rfl
  have hInt18 : (3101997211271805001232170374965203722360481 : Int) * 1099511627776 < ((1083529120655 : Int)+1) * 3147752965842969702347765356488324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 74073286082920747058697895649743435679743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK)) = N3.frac (1083529120655) 1099511627776 := root129_rdn_cert (1083529120655 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P06LogDown = N3.frac (1083529120655) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083529120655 : Int) * 1099511627776 = (1083529120655 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK)) = q11EdgeS001G038082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P06LogUp_exact : rup (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK) = q11EdgeS001G038082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P06LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogArgument = N3.frac (3101997211271805001232170374965203722360481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3147752965842969702347765356488324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3101997211271805001232170374965203722360481 : Int) * 1 * (3147752965842969702347765356488324050000000 : Int) = (3101997211271805001232170374965203722360481 : Int) * 1573876482921484851173882678244162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK) = N3.frac (3101997211271805001232170374965203722360481) (3147752965842969702347765356488324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3147752965842969702347765356488324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1083529120656 : Int)-1) * 3147752965842969702347765356488324050000000 < (3101997211271805001232170374965203722360481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3073679679760048955289067460838580614320255 rfl
  have hInt18 : (3101997211271805001232170374965203722360481 : Int) * 1099511627776 ≤ (1083529120656 : Int) * 3147752965842969702347765356488324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 74073286082920747058697895649743435679744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK)) = N3.frac (1083529120656) 1099511627776 := root129_rup_cert (1083529120656 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P06LogUp = N3.frac (67720570041) (68719476736) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1083529120656 : Int) * 68719476736 = (67720570041 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P06LogArgument / pow2z q11EdgeS001G038082P06LogK)) = q11EdgeS001G038082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P06LogY_exact : logCoordinate q11EdgeS001G038082P06LogDown = q11EdgeS001G038082P06LogY := by
  have hBridge1 : q11EdgeS001G038082P06LogDown = N3.frac (1083529120655) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1083529120655 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-15982507121 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P06LogDown - (1 : Rat)) = N3.frac (-15982507121) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1083529120655 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2183040748431 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P06LogDown + (1 : Rat)) = N3.frac (2183040748431) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-15982507121 : Int) * 1099511627776 * (2183040748431 : Int) = (-15982507121 : Int) * 1099511627776 * (2183040748431 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P06LogDown - (1 : Rat)) / (q11EdgeS001G038082P06LogDown + (1 : Rat))) = N3.frac (-15982507121) (2183040748431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P06LogDown = ((q11EdgeS001G038082P06LogDown - (1 : Rat)) / (q11EdgeS001G038082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P06LogDown = N3.frac (-15982507121) (2183040748431) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt23 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-15982507121 : Int) * 2183040748431 = (-15982507121 : Int) * 2183040748431 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P06LogDown = q11EdgeS001G038082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P06LogH0 : Rat := ((135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276 : Rat) / 135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055)
def q11EdgeS001G038082P06LogH1 : Rat := ((9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381 : Rat) / 28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255)
def q11EdgeS001G038082P06LogH2 : Rat := ((1190639719859714172871967179487088196040900722168246593301044899425929143456 : Rat) / 5952970675359527500586863656311117729523218170376931753075672152479945474455)
def q11EdgeS001G038082P06LogH3 : Rat := ((249837807510679964892179539405288920669826103935351 : Rat) / 1748791743968041803769812525045179096807973617026317)
def q11EdgeS001G038082P06LogH4 : Rat := ((5824959440801871362217460 : Rat) / 52422336002411986918579371)
def q11EdgeS001G038082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P06LogP1 : Rat := ((255440533872815708641 : Rat) / 4765666909310180628961761)
def q11EdgeS001G038082P06LogP2 : Rat := ((65249866345229109413866752556491002066881 : Rat) / 22711581090494049399607954870716611646856800221121)
def q11EdgeS001G038082P06LogP3 : Rat := ((16667460694355194048635122746574607962211276640917935691618721 : Rat) / 108235830461082318192488430114747595082240330370489668237739493681453554081)
def q11EdgeS001G038082P06LogP4 : Rat := ((4257545058070262376291426279023972261026827067680723473030887862425353413997068161 : Rat) / 515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641)
def q11EdgeS001G038082P06LogP5 : Rat := ((1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201 : Rat) / 2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801)
def q11EdgeS001G038082P06LogP6 : Rat := ((277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841 : Rat) / 11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561)
theorem q11EdgeS001G038082P06LogH6_exact : hsum (q11EdgeS001G038082P06LogY ^ 2) 6 0 = q11EdgeS001G038082P06LogH6 := by
  have hBridge1 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt2 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge6 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge8 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P06LogH5_exact : hsum (q11EdgeS001G038082P06LogY ^ 2) 5 1 = q11EdgeS001G038082P06LogH5 := by
  have hBridge1 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt2 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge6 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge8 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (255440533872815708641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4765666909310180628961761 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH6)) = q11EdgeS001G038082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 5 0 q11EdgeS001G038082P06LogH6 q11EdgeS001G038082P06LogH5 q11EdgeS001G038082P06LogH6_exact hBridge32
theorem q11EdgeS001G038082P06LogH4_exact : hsum (q11EdgeS001G038082P06LogY ^ 2) 4 2 = q11EdgeS001G038082P06LogH4 := by
  have hBridge1 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt2 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge6 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge8 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogH4 = N3.frac (5824959440801871362217460) (52422336002411986918579371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52422336002411986918579371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (255440533872815708641 : Int) * (1 : Int) * (52422336002411986918579371 : Int) = (255440533872815708641 : Int) * 4765666909310180628961761 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH5) = N3.frac (255440533872815708641) (52422336002411986918579371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52422336002411986918579371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (52422336002411986918579371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52422336002411986918579371 + (255440533872815708641 : Int) * 9) * (52422336002411986918579371 : Int) = (5824959440801871362217460 : Int) * 9 * 52422336002411986918579371 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH5)) = N3.frac (5824959440801871362217460) (52422336002411986918579371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (52422336002411986918579371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (52422336002411986918579371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5824959440801871362217460 : Int) * 52422336002411986918579371 = (5824959440801871362217460 : Int) * 52422336002411986918579371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH5)) = q11EdgeS001G038082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 4 1 q11EdgeS001G038082P06LogH5 q11EdgeS001G038082P06LogH4 q11EdgeS001G038082P06LogH5_exact hBridge32
theorem q11EdgeS001G038082P06LogH3_exact : hsum (q11EdgeS001G038082P06LogY ^ 2) 3 3 = q11EdgeS001G038082P06LogH3 := by
  have hBridge1 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt2 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge6 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge8 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogH3 = N3.frac (249837807510679964892179539405288920669826103935351) (1748791743968041803769812525045179096807973617026317) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P06LogH4 = N3.frac (5824959440801871362217460) (52422336002411986918579371) := rfl
  have hInt19 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (52422336002411986918579371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (249827391995434543395687503577882728115424802432331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (255440533872815708641 : Int) * (5824959440801871362217460 : Int) * (249827391995434543395687503577882728115424802432331 : Int) = (1487930749345928070290832486598936343043071860 : Int) * 4765666909310180628961761 * 52422336002411986918579371 := rfl
  have hBridge23 : ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH4) = N3.frac (1487930749345928070290832486598936343043071860) (249827391995434543395687503577882728115424802432331) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (249827391995434543395687503577882728115424802432331 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1748791743968041803769812525045179096807973617026317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 249827391995434543395687503577882728115424802432331 + (1487930749345928070290832486598936343043071860 : Int) * 7) * (1748791743968041803769812525045179096807973617026317 : Int) = (249837807510679964892179539405288920669826103935351 : Int) * 7 * 249827391995434543395687503577882728115424802432331 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH4)) = N3.frac (249837807510679964892179539405288920669826103935351) (1748791743968041803769812525045179096807973617026317) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1748791743968041803769812525045179096807973617026317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1748791743968041803769812525045179096807973617026317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (249837807510679964892179539405288920669826103935351 : Int) * 1748791743968041803769812525045179096807973617026317 = (249837807510679964892179539405288920669826103935351 : Int) * 1748791743968041803769812525045179096807973617026317 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH4)) = q11EdgeS001G038082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 3 2 q11EdgeS001G038082P06LogH4 q11EdgeS001G038082P06LogH3 q11EdgeS001G038082P06LogH4_exact hBridge32
theorem q11EdgeS001G038082P06LogH2_exact : hsum (q11EdgeS001G038082P06LogY ^ 2) 2 4 = q11EdgeS001G038082P06LogH2 := by
  have hBridge1 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt2 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge6 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge8 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogH2 = N3.frac (1190639719859714172871967179487088196040900722168246593301044899425929143456) (5952970675359527500586863656311117729523218170376931753075672152479945474455) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P06LogH3 = N3.frac (249837807510679964892179539405288920669826103935351) (1748791743968041803769812525045179096807973617026317) := rfl
  have hInt19 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1748791743968041803769812525045179096807973617026317 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1190594135071905500117372731262223545904643634075386350615134430495989094891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (255440533872815708641 : Int) * (249837807510679964892179539405288920669826103935351 : Int) * (1190594135071905500117372731262223545904643634075386350615134430495989094891 : Int) = (9116957561734550918889644972930027251417618572048537182093785988009713 : Int) * 4765666909310180628961761 * 1748791743968041803769812525045179096807973617026317 := rfl
  have hBridge23 : ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH3) = N3.frac (9116957561734550918889644972930027251417618572048537182093785988009713) (1190594135071905500117372731262223545904643634075386350615134430495989094891) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1190594135071905500117372731262223545904643634075386350615134430495989094891 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (5952970675359527500586863656311117729523218170376931753075672152479945474455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1190594135071905500117372731262223545904643634075386350615134430495989094891 + (9116957561734550918889644972930027251417618572048537182093785988009713 : Int) * 5) * (5952970675359527500586863656311117729523218170376931753075672152479945474455 : Int) = (1190639719859714172871967179487088196040900722168246593301044899425929143456 : Int) * 5 * 1190594135071905500117372731262223545904643634075386350615134430495989094891 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH3)) = N3.frac (1190639719859714172871967179487088196040900722168246593301044899425929143456) (5952970675359527500586863656311117729523218170376931753075672152479945474455) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5952970675359527500586863656311117729523218170376931753075672152479945474455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (5952970675359527500586863656311117729523218170376931753075672152479945474455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1190639719859714172871967179487088196040900722168246593301044899425929143456 : Int) * 5952970675359527500586863656311117729523218170376931753075672152479945474455 = (1190639719859714172871967179487088196040900722168246593301044899425929143456 : Int) * 5952970675359527500586863656311117729523218170376931753075672152479945474455 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH3)) = q11EdgeS001G038082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 2 3 q11EdgeS001G038082P06LogH3 q11EdgeS001G038082P06LogH2 q11EdgeS001G038082P06LogH3_exact hBridge32
theorem q11EdgeS001G038082P06LogH1_exact : hsum (q11EdgeS001G038082P06LogY ^ 2) 1 5 = q11EdgeS001G038082P06LogH1 := by
  have hBridge1 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt2 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge6 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge8 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogH1 = N3.frac (9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381) (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P06LogH2 = N3.frac (1190639719859714172871967179487088196040900722168246593301044899425929143456) (5952970675359527500586863656311117729523218170376931753075672152479945474455) := rfl
  have hInt19 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5952970675359527500586863656311117729523218170376931753075672152479945474455 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (255440533872815708641 : Int) * (1190639719859714172871967179487088196040900722168246593301044899425929143456 : Int) * (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) = (304137645691145124371547583989645687342413093007846919907459946926776361762835021483402787803296 : Int) * 4765666909310180628961761 * 5952970675359527500586863656311117729523218170376931753075672152479945474455 := rfl
  have hBridge23 : ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH2) = N3.frac (304137645691145124371547583989645687342413093007846919907459946926776361762835021483402787803296) (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 + (304137645691145124371547583989645687342413093007846919907459946926776361762835021483402787803296 : Int) * 3) * (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) = (9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381 : Int) * 3 * 28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH2)) = N3.frac (9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381) (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381 : Int) * 28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 = (9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381 : Int) * 28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH2)) = q11EdgeS001G038082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 1 4 q11EdgeS001G038082P06LogH2 q11EdgeS001G038082P06LogH1 q11EdgeS001G038082P06LogH2_exact hBridge32
theorem q11EdgeS001G038082P06LogH0_exact : hsum (q11EdgeS001G038082P06LogY ^ 2) 0 6 = q11EdgeS001G038082P06LogH0 := by
  have hBridge1 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt2 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge6 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge8 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P06LogH0 = N3.frac (135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276) (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P06LogH1 = N3.frac (9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381) (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255) := rfl
  have hInt19 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (255440533872815708641 : Int) * (9456929257530617170356448748449456658470307219571591368225439882829766647455979861457641635186908381 : Int) * (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) = (2415683058341071525294194679589858165342164304175292441665062532319259222667785374615964018846311918485094512048457020221 : Int) * 4765666909310180628961761 * 28369875359654778075696231602596401038348894419435750563916597268648519613282651079308474697197315255 := rfl
  have hBridge23 : ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH1) = N3.frac (2415683058341071525294194679589858165342164304175292441665062532319259222667785374615964018846311918485094512048457020221) (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 + (2415683058341071525294194679589858165342164304175292441665062532319259222667785374615964018846311918485094512048457020221 : Int) * 1) * (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) = (135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276 : Int) * 1 * 135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH1)) = N3.frac (135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276) (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276 : Int) * 135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 = (135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276 : Int) * 135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P06LogY ^ 2) * q11EdgeS001G038082P06LogH1)) = q11EdgeS001G038082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 0 5 q11EdgeS001G038082P06LogH1 q11EdgeS001G038082P06LogH0 q11EdgeS001G038082P06LogH1_exact hBridge32
theorem q11EdgeS001G038082P06LogP0_exact : (q11EdgeS001G038082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P06LogP0 := by
  have hBridge1 : q11EdgeS001G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P06LogP1_exact : (q11EdgeS001G038082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P06LogP1 := by
  have hBridge1 : q11EdgeS001G038082P06LogP1 = N3.frac (255440533872815708641) (4765666909310180628961761) := rfl
  have hBridge2 : q11EdgeS001G038082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt4 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge8 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge10 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (255440533872815708641 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 1 * 4765666909310180628961761 := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogP0 * (q11EdgeS001G038082P06LogY ^ 2)) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (255440533872815708641 : Int) * 4765666909310180628961761 = (255440533872815708641 : Int) * 4765666909310180628961761 := rfl
  have hBridge19 : (q11EdgeS001G038082P06LogP0 * (q11EdgeS001G038082P06LogY ^ 2)) = q11EdgeS001G038082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 0 q11EdgeS001G038082P06LogP0 q11EdgeS001G038082P06LogP1 q11EdgeS001G038082P06LogP0_exact hBridge19
theorem q11EdgeS001G038082P06LogP2_exact : (q11EdgeS001G038082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P06LogP2 := by
  have hBridge1 : q11EdgeS001G038082P06LogP2 = N3.frac (65249866345229109413866752556491002066881) (22711581090494049399607954870716611646856800221121) := rfl
  have hBridge2 : q11EdgeS001G038082P06LogP1 = N3.frac (255440533872815708641) (4765666909310180628961761) := rfl
  have hBridge3 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt4 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge8 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge10 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge9.trans hBridge8
  have hInt11 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22711581090494049399607954870716611646856800221121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (255440533872815708641 : Int) * (255440533872815708641 : Int) * (22711581090494049399607954870716611646856800221121 : Int) = (65249866345229109413866752556491002066881 : Int) * 4765666909310180628961761 * 4765666909310180628961761 := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogP1 * (q11EdgeS001G038082P06LogY ^ 2)) = N3.frac (65249866345229109413866752556491002066881) (22711581090494049399607954870716611646856800221121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22711581090494049399607954870716611646856800221121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22711581090494049399607954870716611646856800221121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (65249866345229109413866752556491002066881 : Int) * 22711581090494049399607954870716611646856800221121 = (65249866345229109413866752556491002066881 : Int) * 22711581090494049399607954870716611646856800221121 := rfl
  have hBridge19 : (q11EdgeS001G038082P06LogP1 * (q11EdgeS001G038082P06LogY ^ 2)) = q11EdgeS001G038082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 1 q11EdgeS001G038082P06LogP1 q11EdgeS001G038082P06LogP2 q11EdgeS001G038082P06LogP1_exact hBridge19
theorem q11EdgeS001G038082P06LogP3_exact : (q11EdgeS001G038082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P06LogP3 := by
  have hBridge1 : q11EdgeS001G038082P06LogP3 = N3.frac (16667460694355194048635122746574607962211276640917935691618721) (108235830461082318192488430114747595082240330370489668237739493681453554081) := rfl
  have hBridge2 : q11EdgeS001G038082P06LogP2 = N3.frac (65249866345229109413866752556491002066881) (22711581090494049399607954870716611646856800221121) := rfl
  have hBridge3 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt4 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge8 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge10 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge9.trans hBridge8
  have hInt11 : (22711581090494049399607954870716611646856800221121 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (108235830461082318192488430114747595082240330370489668237739493681453554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (65249866345229109413866752556491002066881 : Int) * (255440533872815708641 : Int) * (108235830461082318192488430114747595082240330370489668237739493681453554081 : Int) = (16667460694355194048635122746574607962211276640917935691618721 : Int) * 22711581090494049399607954870716611646856800221121 * 4765666909310180628961761 := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogP2 * (q11EdgeS001G038082P06LogY ^ 2)) = N3.frac (16667460694355194048635122746574607962211276640917935691618721) (108235830461082318192488430114747595082240330370489668237739493681453554081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (108235830461082318192488430114747595082240330370489668237739493681453554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (108235830461082318192488430114747595082240330370489668237739493681453554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (16667460694355194048635122746574607962211276640917935691618721 : Int) * 108235830461082318192488430114747595082240330370489668237739493681453554081 = (16667460694355194048635122746574607962211276640917935691618721 : Int) * 108235830461082318192488430114747595082240330370489668237739493681453554081 := rfl
  have hBridge19 : (q11EdgeS001G038082P06LogP2 * (q11EdgeS001G038082P06LogY ^ 2)) = q11EdgeS001G038082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 2 q11EdgeS001G038082P06LogP2 q11EdgeS001G038082P06LogP3 q11EdgeS001G038082P06LogP2_exact hBridge19
theorem q11EdgeS001G038082P06LogP4_exact : (q11EdgeS001G038082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P06LogP4 := by
  have hBridge1 : q11EdgeS001G038082P06LogP4 = N3.frac (4257545058070262376291426279023972261026827067680723473030887862425353413997068161) (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641) := rfl
  have hBridge2 : q11EdgeS001G038082P06LogP3 = N3.frac (16667460694355194048635122746574607962211276640917935691618721) (108235830461082318192488430114747595082240330370489668237739493681453554081) := rfl
  have hBridge3 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt4 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge8 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge10 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge9.trans hBridge8
  have hInt11 : (108235830461082318192488430114747595082240330370489668237739493681453554081 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (16667460694355194048635122746574607962211276640917935691618721 : Int) * (255440533872815708641 : Int) * (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 : Int) = (4257545058070262376291426279023972261026827067680723473030887862425353413997068161 : Int) * 108235830461082318192488430114747595082240330370489668237739493681453554081 * 4765666909310180628961761 := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogP3 * (q11EdgeS001G038082P06LogY ^ 2)) = N3.frac (4257545058070262376291426279023972261026827067680723473030887862425353413997068161) (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4257545058070262376291426279023972261026827067680723473030887862425353413997068161 : Int) * 515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 = (4257545058070262376291426279023972261026827067680723473030887862425353413997068161 : Int) * 515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 := rfl
  have hBridge19 : (q11EdgeS001G038082P06LogP3 * (q11EdgeS001G038082P06LogY ^ 2)) = q11EdgeS001G038082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 3 q11EdgeS001G038082P06LogP3 q11EdgeS001G038082P06LogP4 q11EdgeS001G038082P06LogP3_exact hBridge19
theorem q11EdgeS001G038082P06LogP5_exact : (q11EdgeS001G038082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P06LogP5 := by
  have hBridge1 : q11EdgeS001G038082P06LogP5 = N3.frac (1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201) (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801) := rfl
  have hBridge2 : q11EdgeS001G038082P06LogP4 = N3.frac (4257545058070262376291426279023972261026827067680723473030887862425353413997068161) (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641) := rfl
  have hBridge3 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt4 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge8 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge10 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge9.trans hBridge8
  have hInt11 : (515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4257545058070262376291426279023972261026827067680723473030887862425353413997068161 : Int) * (255440533872815708641 : Int) * (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 : Int) = (1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201 : Int) * 515815915630086874103567847319934564333616262171559101162119950339063992968775474169244994494496641 * 4765666909310180628961761 := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogP4 * (q11EdgeS001G038082P06LogY ^ 2)) = N3.frac (1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201) (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201 : Int) * 2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 = (1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201 : Int) * 2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 := rfl
  have hBridge19 : (q11EdgeS001G038082P06LogP4 * (q11EdgeS001G038082P06LogY ^ 2)) = q11EdgeS001G038082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 4 q11EdgeS001G038082P06LogP4 q11EdgeS001G038082P06LogP5 q11EdgeS001G038082P06LogP4_exact hBridge19
theorem q11EdgeS001G038082P06LogP6_exact : (q11EdgeS001G038082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P06LogP6 := by
  have hBridge1 : q11EdgeS001G038082P06LogP6 = N3.frac (277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841) (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561) := rfl
  have hBridge2 : q11EdgeS001G038082P06LogP5 = N3.frac (1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201) (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801) := rfl
  have hBridge3 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hInt4 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge8 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge10 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge9.trans hBridge8
  have hInt11 : (2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1087549582621035979780312043975692019392825976302048171166131847490179990508971308485889508239593679201 : Int) * (255440533872815708641 : Int) * (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 : Int) = (277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841 : Int) * 2458206840413837005849249321945286083337073593425442769585548447279563350024983275328446021686766484115999414799292131944801 * 4765666909310180628961761 := rfl
  have hBridge15 : (q11EdgeS001G038082P06LogP5 * (q11EdgeS001G038082P06LogY ^ 2)) = N3.frac (277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841) (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841 : Int) * 11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 = (277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841 : Int) * 11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 := rfl
  have hBridge19 : (q11EdgeS001G038082P06LogP5 * (q11EdgeS001G038082P06LogY ^ 2)) = q11EdgeS001G038082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06LogY ^ 2) 5 q11EdgeS001G038082P06LogP5 q11EdgeS001G038082P06LogP6 q11EdgeS001G038082P06LogP5_exact hBridge19
def q11EdgeS001G038082P06LogPositive : QI := ⟨((746023578665 : Rat) / 1099511627776), ((746023578667 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P06LogPositive_exact : logPos q11EdgeS001G038082P06LogArgument q11EdgeS001G038082P06LogK = q11EdgeS001G038082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P06LogArgument q11EdgeS001G038082P06LogK q11EdgeS001G038082P06LogDown q11EdgeS001G038082P06LogUp q11EdgeS001G038082P06LogY q11EdgeS001G038082P06LogH0 q11EdgeS001G038082P06LogP6 q11EdgeS001G038082P06LogPositive
    q11EdgeS001G038082P06LogDown_exact q11EdgeS001G038082P06LogUp_exact q11EdgeS001G038082P06LogY_exact q11EdgeS001G038082P06LogH0_exact q11EdgeS001G038082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P06LogDown = N3.frac (1083529120655) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P06LogUp = N3.frac (67720570041) (68719476736) := rfl
  have hBridge6 : q11EdgeS001G038082P06LogY = N3.frac (-15982507121) (2183040748431) := rfl
  have hBridge7 : q11EdgeS001G038082P06LogH0 = N3.frac (135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276) (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055) := rfl
  have hBridge8 : q11EdgeS001G038082P06LogP6 = N3.frac (277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841) (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1083529120655 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1083529120654 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2183040748431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2183040748430 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-15982507121 : Int) * 1 < (0 : Int) * 2183040748431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15982507120 rfl
  have hBridge16 : q11EdgeS001G038082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082P06LogY) = N3.frac (15982507121) (2183040748431) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-15982507121) (2183040748431))
  have hInt18 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-15982507121 : Int) * (135203791905819376393234006901670324441704389802703527619646829662908303510596747928439147156791002938298452908473115713984276 : Int) * (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 : Int) = (-2160895566920960344544641811525309107183920759398668915232825634592505990428141822725720667848579107970086947232954733135810690452029396 : Int) * 2183040748431 * 135201376222761035321708712706990734583539047638399352327205164600375984251374080143064531192772156626379967813961067256964055 := rfl
  have hBridge22 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0) = N3.frac (-2160895566920960344544641811525309107183920759398668915232825634592505990428141822725720667848579107970086947232954733135810690452029396) (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-2160895566920960344544641811525309107183920759398668915232825634592505990428141822725720667848579107970086947232954733135810690452029396 : Int) * (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 : Int) = (-4321791133841920689089283623050618214367841518797337830465651269185011980856283645451441335697158215940173894465909466271621380904058792 : Int) * 1 * 295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) = N3.frac (-4321791133841920689089283623050618214367841518797337830465651269185011980856283645451441335697158215940173894465909466271621380904058792) (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (25574311443060381985159183827230392578474331095215475011344311557703311436460899942131284839341242559453716245470140701469665351166104332196812433972852697843791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (15982507121 : Int) * (277804245997875327324863428264981012640300588647558272892016797847251720847526558026069485847878369001902419658725237675841 : Int) * (25574311443060381985159183827230392578474331095215475011344311557703311436460899942131284839341242559453716245470140701469665351166104332196812433972852697843791 : Int) = (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761 : Int) * 2183040748431 * 11714994995600155028373074147492549516489850813177926677374427625551098109804213630191784567059571629695956950168290333693364580908988235626391754561 := rfl
  have hBridge32 : ((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) = N3.frac (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761) (25574311443060381985159183827230392578474331095215475011344311557703311436460899942131284839341242559453716245470140701469665351166104332196812433972852697843791) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2183040748431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-15982507121 : Int) * (-15982507121 : Int) * (4765666909310180628961761 : Int) = (255440533872815708641 : Int) * 2183040748431 * 2183040748431 := rfl
  have hBridge37 : (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) = N3.frac (255440533872815708641) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082P06LogY ^ 2) = (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogY) := pow_two q11EdgeS001G038082P06LogY
  have hBridge39 : (q11EdgeS001G038082P06LogY ^ 2) = N3.frac (255440533872815708641) (4765666909310180628961761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4765666909310180628961761 - (255440533872815708641 : Int) * 1) * (4765666909310180628961761 : Int) = (4765411468776307813253120 : Int) * 1 * 4765666909310180628961761 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2)) = N3.frac (4765411468776307813253120) (4765666909310180628961761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (25574311443060381985159183827230392578474331095215475011344311557703311436460899942131284839341242559453716245470140701469665351166104332196812433972852697843791 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4765666909310180628961761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (25572940655740839629745752941061668526010300616326624519000868986833191952779979968720083068154144909640247608283105457086879805456290514399969812611477505310720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4765411468776307813253120 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761 : Int) * 4765666909310180628961761 * (25572940655740839629745752941061668526010300616326624519000868986833191952779979968720083068154144909640247608283105457086879805456290514399969812611477505310720 : Int) = (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761 : Int) * 25574311443060381985159183827230392578474331095215475011344311557703311436460899942131284839341242559453716245470140701469665351166104332196812433972852697843791 * (4765411468776307813253120 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))) = N3.frac (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761) (25572940655740839629745752941061668526010300616326624519000868986833191952779979968720083068154144909640247608283105457086879805456290514399969812611477505310720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (25572940655740839629745752941061668526010300616326624519000868986833191952779979968720083068154144909640247608283105457086879805456290514399969812611477505310720 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761 : Int) * (12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 : Int) = (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761 : Int) * 1 * 25572940655740839629745752941061668526010300616326624519000868986833191952779979968720083068154144909640247608283105457086879805456290514399969812611477505310720 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2)))) = N3.frac (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761) (12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G038082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G038082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G038082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((67720570041 : Int) * 1099511627776 - (1083529120655 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G038082P06LogUp - q11EdgeS001G038082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1083529120655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1083529120655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1083529120655 : Int) = (1 : Int) * 1099511627776 * (1083529120655 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082P06LogUp - q11EdgeS001G038082P06LogDown) / q11EdgeS001G038082P06LogDown) = N3.frac (1) (1083529120655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (28130234721314923592720328235167835378611330677959286970900955885516511148057977965592091374969559400604272369111416002795567786001919565839966793872625255841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-4321791133841920689089283623050618214367841518797337830465651269185011980856283645451441335697158215940173894465909466271621380904058792 : Int) * 12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 - (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761 : Int) * 295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705) * (28130234721314923592720328235167835378611330677959286970900955885516511148057977965592091374969559400604272369111416002795567786001919565839966793872625255841792 : Int) = (-411902260697321039507641573025106885375324286228514529206173802895308328554983825397835303118957694687239284242710165211791332262470959182341688131909343908895 : Int) * 295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 * 12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) = N3.frac (-411902260697321039507641573025106885375324286228514529206173802895308328554983825397835303118957694687239284242710165211791332262470959182341688131909343908895) (28130234721314923592720328235167835378611330677959286970900955885516511148057977965592091374969559400604272369111416002795567786001919565839966793872625255841792) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (28130234721314923592720328235167835378611330677959286970900955885516511148057977965592091374969559400604272369111416002795567786001919565839966793872625255841792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (13413541184098684116707004659255902947717347468356746182871320669897323202160824759288831412777690601637016472392757417104514973641357214851363560615837696000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-411902260697321039507641573025106885375324286228514529206173802895308328554983825397835303118957694687239284242710165211791332262470959182341688131909343908895 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 28130234721314923592720328235167835378611330677959286970900955885516511148057977965592091374969559400604272369111416002795567786001919565839966793872625255841792) * (13413541184098684116707004659255902947717347468356746182871320669897323202160824759288831412777690601637016472392757417104514973641357214851363560615837696000000000000000000000 : Int) = (9101147949634359896517488540688205965232947831749484200351993157150600736492431708152825467272923838734421401923326154435665160243974973390339908115743942868535165555468086357 : Int) * 28130234721314923592720328235167835378611330677959286970900955885516511148057977965592091374969559400604272369111416002795567786001919565839966793872625255841792 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) + ((q11EdgeS001G038082P06LogK : Rat) * L2.lo)) = N3.frac (9101147949634359896517488540688205965232947831749484200351993157150600736492431708152825467272923838734421401923326154435665160243974973390339908115743942868535165555468086357) (13413541184098684116707004659255902947717347468356746182871320669897323202160824759288831412777690601637016472392757417104514973641357214851363560615837696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-4321791133841920689089283623050618214367841518797337830465651269185011980856283645451441335697158215940173894465909466271621380904058792 : Int) * 12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 + (4440008339905078169839835622597531709453395169640091855759119735645318098725097368888275261204524755314771084742706500936546272163761 : Int) * 295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705) * (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 : Int) = (-686503767828868399179402589148450316321633898222062982961723802167282636897632766762847443799263433828018101890498359853137348129130310524055140018509577313911 : Int) * 295150113538237458325967415049642613231031557649244285159247624131693335684117941155669769728999473939310480974775259235338338824064647705 * 12786470327870419814872876470530834263005150308163312259500434493416595976389989984360041534077072454820123804141552728543439902728145257199984906305738752655360 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) = N3.frac (-686503767828868399179402589148450316321633898222062982961723802167282636897632766762847443799263433828018101890498359853137348129130310524055140018509577313911) (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1083529120655 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-686503767828868399179402589148450316321633898222062982961723802167282636897632766762847443799263433828018101890498359853137348129130310524055140018509577313911 : Int) * 1083529120655 + (1 : Int) * 46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320) * (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 : Int) = (-686503767785598934942776098132183463450811558285968862600851086429721320285832932348274683261818600344518461626117165456919664865447745993048854888005506293367 : Int) * 46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 * 1083529120655 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) + ((q11EdgeS001G038082P06LogUp - q11EdgeS001G038082P06LogDown) / q11EdgeS001G038082P06LogDown)) = N3.frac (-686503767785598934942776098132183463450811558285968862600851086429721320285832932348274683261818600344518461626117165456919664865447745993048854888005506293367) (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (4471180394699561372235668219751967649239115822785582060957106889965774400720274919762943804259230200545672157464252472368171657880452404950454520205279232000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-686503767785598934942776098132183463450811558285968862600851086429721320285832932348274683261818600344518461626117165456919664865447745993048854888005506293367 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320) * (4471180394699561372235668219751967649239115822785582060957106889965774400720274919762943804259230200545672157464252472368171657880452404950454520205279232000000000000000000000 : Int) = (3033715983215579796516346975477292418050410698372712983570235194400172465497805462438345152322812284898072816614837124628274896597589863297908474917389011537766301839964172601 : Int) * 46883724535524872654533880391946392297685551129932144951501593142527518580096629942653485624949265667673787281852360004659279643336532609733277989787708759736320 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) + ((q11EdgeS001G038082P06LogUp - q11EdgeS001G038082P06LogDown) / q11EdgeS001G038082P06LogDown)) + ((q11EdgeS001G038082P06LogK : Rat) * L2.hi)) = N3.frac (3033715983215579796516346975477292418050410698372712983570235194400172465497805462438345152322812284898072816614837124628274896597589863297908474917389011537766301839964172601) (4471180394699561372235668219751967649239115822785582060957106889965774400720274919762943804259230200545672157464252472368171657880452404950454520205279232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (13413541184098684116707004659255902947717347468356746182871320669897323202160824759288831412777690601637016472392757417104514973641357214851363560615837696000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (746023578665 : Int) * 13413541184098684116707004659255902947717347468356746182871320669897323202160824759288831412777690601637016472392757417104514973641357214851363560615837696000000000000000000000 ≤ (9101147949634359896517488540688205965232947831749484200351993157150600736492431708152825467272923838734421401923326154435665160243974973390339908115743942868535165555468086357 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1017996576604607852598515036413782268987512736672537033084196376902284343038088768599754870374259322249213472180220044141348617987388260672006389867090812590362848004807852032 rfl
  have hInt115 : (9101147949634359896517488540688205965232947831749484200351993157150600736492431708152825467272923838734421401923326154435665160243974973390339908115743942868535165555468086357 : Int) * 1099511627776 < ((746023578665 : Int)+1) * 13413541184098684116707004659255902947717347468356746182871320669897323202160824759288831412777690601637016472392757417104514973641357214851363560615837696000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12395544607494076264108489622842120678729834731684209149787124292995038859122735990689076542403431279387803000212537372963166355653968954179357170748746883409637151995192147967 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) + ((q11EdgeS001G038082P06LogK : Rat) * L2.lo))) = N3.frac (746023578665) 1099511627776 := root129_rdn_cert (746023578665 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (4471180394699561372235668219751967649239115822785582060957106889965774400720274919762943804259230200545672157464252472368171657880452404950454520205279232000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((746023578667 : Int)-1) * 4471180394699561372235668219751967649239115822785582060957106889965774400720274919762943804259230200545672157464252472368171657880452404950454520205279232000000000000000000000 < (3033715983215579796516346975477292418050410698372712983570235194400172465497805462438345152322812284898072816614837124628274896597589863297908474917389011537766301839964172601 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 405283975556578771043928515325533328941613003526203439944922791276258496451959241650875412982695951678011530508210345444791084896371285865641601257006923138751266046529765375 rfl
  have hInt119 : (3033715983215579796516346975477292418050410698372712983570235194400172465497805462438345152322812284898072816614837124628274896597589863297908474917389011537766301839964172601 : Int) * 1099511627776 ≤ (746023578667 : Int) * 4471180394699561372235668219751967649239115822785582060957106889965774400720274919762943804259230200545672157464252472368171657880452404950454520205279232000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4065896419142982601191739704426434320297502819259378621012184098689515904268315678112068391276534248867660626956042126923380572984081119084812918948272308861248733953470234624 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) + ((q11EdgeS001G038082P06LogUp - q11EdgeS001G038082P06LogDown) / q11EdgeS001G038082P06LogDown)) + ((q11EdgeS001G038082P06LogK : Rat) * L2.hi))) = N3.frac (746023578667) 1099511627776 := root129_rup_cert (746023578667 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082P06LogPositive.lo = N3.frac (746023578665) (1099511627776) := rfl
  have hBridge122 : q11EdgeS001G038082P06LogPositive.hi = N3.frac (746023578667) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (746023578665 : Int) * 1099511627776 = (746023578665 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) + ((q11EdgeS001G038082P06LogK : Rat) * L2.lo))) = q11EdgeS001G038082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (746023578667 : Int) * 1099511627776 = (746023578667 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082P06LogY * q11EdgeS001G038082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P06LogY) * q11EdgeS001G038082P06LogP6) / ((1 : Rat) - (q11EdgeS001G038082P06LogY ^ 2))))) + ((q11EdgeS001G038082P06LogUp - q11EdgeS001G038082P06LogDown) / q11EdgeS001G038082P06LogDown)) + ((q11EdgeS001G038082P06LogK : Rat) * L2.hi))) = q11EdgeS001G038082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082P06LogValue : QI := ⟨((746023578665 : Rat) / 1099511627776), ((746023578667 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P06LogValue_exact : logI q11EdgeS001G038082P06LogArgument = q11EdgeS001G038082P06LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P06LogArgument q11EdgeS001G038082P06LogK q11EdgeS001G038082P06LogPositive q11EdgeS001G038082P06LogValue q11EdgeS001G038082P06LogK_exact q11EdgeS001G038082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P06LogArgument = N3.frac (3101997211271805001232170374965203722360481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (3101997211271805001232170374965203722360481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3101997211271805001232170374965203722360480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P06LogPositive.lo = N3.frac (746023578665) (1099511627776) := rfl
  have hBridge10 : q11EdgeS001G038082P06LogPositive.hi = N3.frac (746023578667) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082P06LogValue.lo = N3.frac (746023578665) (1099511627776) := rfl
  have hBridge12 : q11EdgeS001G038082P06LogValue.hi = N3.frac (746023578667) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (746023578665 : Int) * 1099511627776 = (746023578665 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS001G038082P06LogPositive.lo = q11EdgeS001G038082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (746023578667 : Int) * 1099511627776 = (746023578667 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082P06LogPositive.hi = q11EdgeS001G038082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P06AtanMagnitude : Rat := ((1752775400500456863441 : Rat) / 172556097175000000000)
def q11EdgeS001G038082P06AtanReduced : Rat := ((172556097175000000000 : Rat) / 1752775400500456863441)
def q11EdgeS001G038082P06AtanRatio : Rat := ((172556097175000000000 : Rat) / 1752775400500456863441)
def q11EdgeS001G038082P06AtanDown : Rat := ((6765250529 : Rat) / 68719476736)
def q11EdgeS001G038082P06AtanUp : Rat := ((108244008465 : Rat) / 1099511627776)
def q11EdgeS001G038082P06AtanIndex : Nat := 0
theorem q11EdgeS001G038082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P06AtanArgument = q11EdgeS001G038082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P06AtanArgument = N3.frac (1752775400500456863441) (172556097175000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (0 : Int) * 172556097175000000000 ≤ (1752775400500456863441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1752775400500456863441 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P06AtanMagnitude = N3.frac (1752775400500456863441) (172556097175000000000) := rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1752775400500456863441 : Int) * 172556097175000000000 = (1752775400500456863441 : Int) * 172556097175000000000 := rfl
  have hBridge11 : q11EdgeS001G038082P06AtanArgument = q11EdgeS001G038082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P06AtanMagnitude = q11EdgeS001G038082P06AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P06AtanMagnitude = N3.frac (1752775400500456863441) (172556097175000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt5 : (1 : Int) * 172556097175000000000 < (1752775400500456863441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580219303325456863440 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (172556097175000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 172556097175000000000 * (1752775400500456863441 : Int) = (172556097175000000000 : Int) * 1 * (1752775400500456863441 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P06AtanMagnitude) = N3.frac (172556097175000000000) (1752775400500456863441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P06AtanReduced = N3.frac (172556097175000000000) (1752775400500456863441) := rfl
  have hInt14 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (172556097175000000000 : Int) * 1752775400500456863441 = (172556097175000000000 : Int) * 1752775400500456863441 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P06AtanMagnitude) = q11EdgeS001G038082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P06AtanIndex_exact : atIdx q11EdgeS001G038082P06AtanReduced = q11EdgeS001G038082P06AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P06AtanReduced = N3.frac (172556097175000000000) (1752775400500456863441) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1752775400500456863441 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1752775400500456863440 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (172556097175000000000 : Int) * 8 < (1 : Int) * 1752775400500456863441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 372326623100456863440 rfl
  have hBridge13 : q11EdgeS001G038082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P06AtanIndex]
theorem q11EdgeS001G038082P06AtanRatio_exact : (q11EdgeS001G038082P06AtanReduced - (q11EdgeS001G038082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P06AtanReduced * ((q11EdgeS001G038082P06AtanIndex : Rat) / 4)) = q11EdgeS001G038082P06AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P06AtanReduced = N3.frac (172556097175000000000) (1752775400500456863441) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((172556097175000000000 : Int) * 1 - (0 : Int) * 1752775400500456863441) * (1752775400500456863441 : Int) = (172556097175000000000 : Int) * 1752775400500456863441 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P06AtanReduced - ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (172556097175000000000) (1752775400500456863441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (172556097175000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1752775400500456863441 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P06AtanReduced * ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P06AtanReduced * ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (172556097175000000000 : Int) * 1 * (1752775400500456863441 : Int) = (172556097175000000000 : Int) * 1752775400500456863441 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P06AtanReduced - ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P06AtanReduced * ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (172556097175000000000) (1752775400500456863441) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P06AtanRatio = N3.frac (172556097175000000000) (1752775400500456863441) := rfl
  have hInt35 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1752775400500456863441 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (172556097175000000000 : Int) * 1752775400500456863441 = (172556097175000000000 : Int) * 1752775400500456863441 := rfl
  have hBridge38 : ((q11EdgeS001G038082P06AtanReduced - ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P06AtanReduced * ((q11EdgeS001G038082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P06AtanDown_exact : rdn q11EdgeS001G038082P06AtanRatio = q11EdgeS001G038082P06AtanDown := by
  have hBridge1 : q11EdgeS001G038082P06AtanRatio = N3.frac (172556097175000000000) (1752775400500456863441) := rfl
  have hInt2 : 0 < (1752775400500456863441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (108244008464 : Int) * 1752775400500456863441 ≤ (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 295442570625503835376 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 < ((108244008464 : Int)+1) * 1752775400500456863441 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1457332829874953028064 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P06AtanRatio) = N3.frac (108244008464) 1099511627776 := root129_rdn_cert (108244008464 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108244008464 : Int) * 68719476736 = (6765250529 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P06AtanRatio) = q11EdgeS001G038082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P06AtanUp_exact : rup q11EdgeS001G038082P06AtanRatio = q11EdgeS001G038082P06AtanUp := by
  have hBridge1 : q11EdgeS001G038082P06AtanRatio = N3.frac (172556097175000000000) (1752775400500456863441) := rfl
  have hInt2 : 0 < (1752775400500456863441 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((108244008465 : Int)-1) * 1752775400500456863441 < (172556097175000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 295442570625503835375 rfl
  have hInt4 : (172556097175000000000 : Int) * 1099511627776 ≤ (108244008465 : Int) * 1752775400500456863441 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1457332829874953028065 rfl
  have hBridge5 : (rup q11EdgeS001G038082P06AtanRatio) = N3.frac (108244008465) 1099511627776 := root129_rup_cert (108244008465 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P06AtanUp = N3.frac (108244008465) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (108244008465 : Int) * 1099511627776 = (108244008465 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P06AtanRatio) = q11EdgeS001G038082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P06AtanH0 : Rat := ((8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773 : Rat) / (3465 * 2 ^ 360))
def q11EdgeS001G038082P06AtanH1 : Rat := ((571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987 : Rat) / (3465 * 2 ^ 288))
def q11EdgeS001G038082P06AtanH2 : Rat := ((72479962706900150569711003306226193825936877150561764365166158874373 : Rat) / (3465 * 2 ^ 216))
def q11EdgeS001G038082P06AtanH3 : Rat := ((2191263259665042015838210181147692834552654015 : Rat) / (693 * 2 ^ 144))
def q11EdgeS001G038082P06AtanH4 : Rat := ((51534113779084884332087 : Rat) / (99 * 2 ^ 72))
def q11EdgeS001G038082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P06AtanP1 : Rat := ((45768614720134779841 : Rat) / (1 * 2 ^ 72))
def q11EdgeS001G038082P06AtanP2 : Rat := ((2094766093400138051629521884645539985281 : Rat) / (1 * 2 ^ 144))
def q11EdgeS001G038082P06AtanP3 : Rat := ((95874542257632785520843717072126680103199106156895315520321 : Rat) / (1 * 2 ^ 216))
def q11EdgeS001G038082P06AtanP4 : Rat := ((4388044986058875895305322143875738891048839948619488606541576651404593696648961 : Rat) / (1 * 2 ^ 288))
def q11EdgeS001G038082P06AtanP5 : Rat := ((200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201 : Rat) / (1 * 2 ^ 360))
def q11EdgeS001G038082P06AtanP6 : Rat := ((9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041 : Rat) / (1 * 2 ^ 432))
theorem q11EdgeS001G038082P06AtanH6_exact : hsum (-q11EdgeS001G038082P06AtanDown ^ 2) 6 0 = q11EdgeS001G038082P06AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge8 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (-45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P06AtanH5_exact : hsum (-q11EdgeS001G038082P06AtanDown ^ 2) 5 1 = q11EdgeS001G038082P06AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge8 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (-45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-45768614720134779841 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH6)) = q11EdgeS001G038082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P06AtanDown ^ 2) 5 0 q11EdgeS001G038082P06AtanH6 q11EdgeS001G038082P06AtanH5 q11EdgeS001G038082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_b5f40a63edc9735b : q11EdgeS001G038082P06AtanH4 = N3.frac (51534113779084884332087) (((99 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanH4_exact : hsum (-q11EdgeS001G038082P06AtanDown ^ 2) 4 2 = q11EdgeS001G038082P06AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge8 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (-45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P06AtanH4 = N3.frac (51534113779084884332087) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b5f40a63edc9735b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-45768614720134779841 : Int) * (1 : Int) * (((11 * 2 ^ 72 : Nat) : Int) : Int) = (-45768614720134779841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH5) = N3.frac (-45768614720134779841) (((11 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 72 : Nat) : Int) + (-45768614720134779841 : Int) * 9) * (((99 * 2 ^ 72 : Nat) : Int) : Int) = (51534113779084884332087 : Int) * 9 * ((11 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH5)) = N3.frac (51534113779084884332087) (((99 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (51534113779084884332087 : Int) * ((99 * 2 ^ 72 : Nat) : Int) = (51534113779084884332087 : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH5)) = q11EdgeS001G038082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P06AtanDown ^ 2) 4 1 q11EdgeS001G038082P06AtanH5 q11EdgeS001G038082P06AtanH4 q11EdgeS001G038082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_405c5a1845b38f68 : q11EdgeS001G038082P06AtanH3 = N3.frac (2191263259665042015838210181147692834552654015) (((693 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanH3_exact : hsum (-q11EdgeS001G038082P06AtanDown ^ 2) 3 3 = q11EdgeS001G038082P06AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge8 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (-45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P06AtanH3 = N3.frac (2191263259665042015838210181147692834552654015) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_405c5a1845b38f68
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P06AtanH4 = N3.frac (51534113779084884332087) (((99 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_b5f40a63edc9735b
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-45768614720134779841 : Int) * (51534113779084884332087 : Int) * (((99 * 2 ^ 144 : Nat) : Int) : Int) = (-2358644998498525024832275406356422077058167 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((99 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH4) = N3.frac (-2358644998498525024832275406356422077058167) (((99 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 144 : Nat) : Int) + (-2358644998498525024832275406356422077058167 : Int) * 7) * (((693 * 2 ^ 144 : Nat) : Int) : Int) = (2191263259665042015838210181147692834552654015 : Int) * 7 * ((99 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH4)) = N3.frac (2191263259665042015838210181147692834552654015) (((693 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (2191263259665042015838210181147692834552654015 : Int) * ((693 * 2 ^ 144 : Nat) : Int) = (2191263259665042015838210181147692834552654015 : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH4)) = q11EdgeS001G038082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P06AtanDown ^ 2) 3 2 q11EdgeS001G038082P06AtanH4 q11EdgeS001G038082P06AtanH3 q11EdgeS001G038082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_ec56481f6db312da : q11EdgeS001G038082P06AtanH2 = N3.frac (72479962706900150569711003306226193825936877150561764365166158874373) (((3465 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanH2_exact : hsum (-q11EdgeS001G038082P06AtanDown ^ 2) 2 4 = q11EdgeS001G038082P06AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge8 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (-45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P06AtanH2 = N3.frac (72479962706900150569711003306226193825936877150561764365166158874373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ec56481f6db312da
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P06AtanH3 = N3.frac (2191263259665042015838210181147692834552654015) (((693 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_405c5a1845b38f68
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-45768614720134779841 : Int) * (2191263259665042015838210181147692834552654015 : Int) * (((693 * 2 ^ 216 : Nat) : Int) : Int) = (-100291083881995962389237975711483154211484792403753946814269711615 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((693 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH3) = N3.frac (-100291083881995962389237975711483154211484792403753946814269711615) (((693 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 216 : Nat) : Int) + (-100291083881995962389237975711483154211484792403753946814269711615 : Int) * 5) * (((3465 * 2 ^ 216 : Nat) : Int) : Int) = (72479962706900150569711003306226193825936877150561764365166158874373 : Int) * 5 * ((693 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH3)) = N3.frac (72479962706900150569711003306226193825936877150561764365166158874373) (((3465 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (72479962706900150569711003306226193825936877150561764365166158874373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) = (72479962706900150569711003306226193825936877150561764365166158874373 : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH3)) = q11EdgeS001G038082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P06AtanDown ^ 2) 2 3 q11EdgeS001G038082P06AtanH3 q11EdgeS001G038082P06AtanH2 q11EdgeS001G038082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_feeb97f20af85c8d : q11EdgeS001G038082P06AtanH1 = N3.frac (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987) (((3465 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanH1_exact : hsum (-q11EdgeS001G038082P06AtanDown ^ 2) 1 5 = q11EdgeS001G038082P06AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge8 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (-45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P06AtanH1 = N3.frac (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_feeb97f20af85c8d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P06AtanH2 = N3.frac (72479962706900150569711003306226193825936877150561764365166158874373) (((3465 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_ec56481f6db312da
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-45768614720134779841 : Int) * (72479962706900150569711003306226193825936877150561764365166158874373 : Int) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (-3317307488061850114784413343963974550832911314057927778771104561965303279402228731914693 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH2) = N3.frac (-3317307488061850114784413343963974550832911314057927778771104561965303279402228731914693) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) + (-3317307488061850114784413343963974550832911314057927778771104561965303279402228731914693 : Int) * 3) * (((3465 * 2 ^ 288 : Nat) : Int) : Int) = (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987 : Int) * 3 * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH2)) = N3.frac (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987) (((3465 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) = (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987 : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH2)) = q11EdgeS001G038082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P06AtanDown ^ 2) 1 4 q11EdgeS001G038082P06AtanH2 q11EdgeS001G038082P06AtanH1 q11EdgeS001G038082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2b0421cbd8c55028 : q11EdgeS001G038082P06AtanH0 = N3.frac (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773) (((3465 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanH0_exact : hsum (-q11EdgeS001G038082P06AtanDown ^ 2) 0 6 = q11EdgeS001G038082P06AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt2 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge6 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge8 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (-45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P06AtanH0 = N3.frac (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2b0421cbd8c55028
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P06AtanH1 = N3.frac (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987) (((3465 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_feeb97f20af85c8d
  have hInt20 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-45768614720134779841 : Int) * (571091030565241721574682083265614095765193942856878685864964788749633915770073820008764987 : Int) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (-26138045348065263736717245394831252894086433385288768288085896557685354133623715021915489655047852603554227067 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((3465 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH1) = N3.frac (-26138045348065263736717245394831252894086433385288768288085896557685354133623715021915489655047852603554227067) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) + (-26138045348065263736717245394831252894086433385288768288085896557685354133623715021915489655047852603554227067 : Int) * 1) * (((3465 * 2 ^ 360 : Nat) : Int) : Int) = (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773 : Int) * 1 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH1)) = N3.frac (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773) (((3465 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) = (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773 : Int) * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P06AtanDown ^ 2)) * q11EdgeS001G038082P06AtanH1)) = q11EdgeS001G038082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P06AtanDown ^ 2) 0 5 q11EdgeS001G038082P06AtanH1 q11EdgeS001G038082P06AtanH0 q11EdgeS001G038082P06AtanH1_exact hBridge33
theorem q11EdgeS001G038082P06AtanP0_exact : (q11EdgeS001G038082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P06AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_34be233850639f56 : q11EdgeS001G038082P06AtanP1 = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanP1_exact : (q11EdgeS001G038082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P06AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P06AtanP1 = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_34be233850639f56
  have hBridge2 : q11EdgeS001G038082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge10 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (45768614720134779841 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 1 * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06AtanP0 * (q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (45768614720134779841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) = (45768614720134779841 : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P06AtanP0 * (q11EdgeS001G038082P06AtanDown ^ 2)) = q11EdgeS001G038082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06AtanDown ^ 2) 0 q11EdgeS001G038082P06AtanP0 q11EdgeS001G038082P06AtanP1 q11EdgeS001G038082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_024fbbdfd1cca930 : q11EdgeS001G038082P06AtanP2 = N3.frac (2094766093400138051629521884645539985281) (((1 * 2 ^ 144 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanP2_exact : (q11EdgeS001G038082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P06AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P06AtanP2 = N3.frac (2094766093400138051629521884645539985281) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_024fbbdfd1cca930
  have hBridge2 : q11EdgeS001G038082P06AtanP1 = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := root158SharedFracBridge_34be233850639f56
  have hBridge3 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge10 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (45768614720134779841 : Int) * (45768614720134779841 : Int) * (((1 * 2 ^ 144 : Nat) : Int) : Int) = (2094766093400138051629521884645539985281 : Int) * ((1 * 2 ^ 72 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06AtanP1 * (q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (2094766093400138051629521884645539985281) (((1 * 2 ^ 144 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2094766093400138051629521884645539985281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) = (2094766093400138051629521884645539985281 : Int) * ((1 * 2 ^ 144 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P06AtanP1 * (q11EdgeS001G038082P06AtanDown ^ 2)) = q11EdgeS001G038082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06AtanDown ^ 2) 1 q11EdgeS001G038082P06AtanP1 q11EdgeS001G038082P06AtanP2 q11EdgeS001G038082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_18b71bbd5e5fb32d : q11EdgeS001G038082P06AtanP3 = N3.frac (95874542257632785520843717072126680103199106156895315520321) (((1 * 2 ^ 216 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanP3_exact : (q11EdgeS001G038082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P06AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P06AtanP3 = N3.frac (95874542257632785520843717072126680103199106156895315520321) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_18b71bbd5e5fb32d
  have hBridge2 : q11EdgeS001G038082P06AtanP2 = N3.frac (2094766093400138051629521884645539985281) (((1 * 2 ^ 144 : Nat) : Int)) := root158SharedFracBridge_024fbbdfd1cca930
  have hBridge3 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge10 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 144 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 144 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2094766093400138051629521884645539985281 : Int) * (45768614720134779841 : Int) * (((1 * 2 ^ 216 : Nat) : Int) : Int) = (95874542257632785520843717072126680103199106156895315520321 : Int) * ((1 * 2 ^ 144 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06AtanP2 * (q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (95874542257632785520843717072126680103199106156895315520321) (((1 * 2 ^ 216 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (95874542257632785520843717072126680103199106156895315520321 : Int) * ((1 * 2 ^ 216 : Nat) : Int) = (95874542257632785520843717072126680103199106156895315520321 : Int) * ((1 * 2 ^ 216 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P06AtanP2 * (q11EdgeS001G038082P06AtanDown ^ 2)) = q11EdgeS001G038082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06AtanDown ^ 2) 2 q11EdgeS001G038082P06AtanP2 q11EdgeS001G038082P06AtanP3 q11EdgeS001G038082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_4cac98657fa5dcc7 : q11EdgeS001G038082P06AtanP4 = N3.frac (4388044986058875895305322143875738891048839948619488606541576651404593696648961) (((1 * 2 ^ 288 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanP4_exact : (q11EdgeS001G038082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P06AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P06AtanP4 = N3.frac (4388044986058875895305322143875738891048839948619488606541576651404593696648961) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4cac98657fa5dcc7
  have hBridge2 : q11EdgeS001G038082P06AtanP3 = N3.frac (95874542257632785520843717072126680103199106156895315520321) (((1 * 2 ^ 216 : Nat) : Int)) := root158SharedFracBridge_18b71bbd5e5fb32d
  have hBridge3 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge10 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 216 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 216 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (95874542257632785520843717072126680103199106156895315520321 : Int) * (45768614720134779841 : Int) * (((1 * 2 ^ 288 : Nat) : Int) : Int) = (4388044986058875895305322143875738891048839948619488606541576651404593696648961 : Int) * ((1 * 2 ^ 216 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06AtanP3 * (q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (4388044986058875895305322143875738891048839948619488606541576651404593696648961) (((1 * 2 ^ 288 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4388044986058875895305322143875738891048839948619488606541576651404593696648961 : Int) * ((1 * 2 ^ 288 : Nat) : Int) = (4388044986058875895305322143875738891048839948619488606541576651404593696648961 : Int) * ((1 * 2 ^ 288 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P06AtanP3 * (q11EdgeS001G038082P06AtanDown ^ 2)) = q11EdgeS001G038082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06AtanDown ^ 2) 3 q11EdgeS001G038082P06AtanP3 q11EdgeS001G038082P06AtanP4 q11EdgeS001G038082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_8251be134b17d38a : q11EdgeS001G038082P06AtanP5 = N3.frac (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201) (((1 * 2 ^ 360 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanP5_exact : (q11EdgeS001G038082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P06AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P06AtanP5 = N3.frac (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8251be134b17d38a
  have hBridge2 : q11EdgeS001G038082P06AtanP4 = N3.frac (4388044986058875895305322143875738891048839948619488606541576651404593696648961) (((1 * 2 ^ 288 : Nat) : Int)) := root158SharedFracBridge_4cac98657fa5dcc7
  have hBridge3 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge10 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 288 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 288 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4388044986058875895305322143875738891048839948619488606541576651404593696648961 : Int) * (45768614720134779841 : Int) * (((1 * 2 ^ 360 : Nat) : Int) : Int) = (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201 : Int) * ((1 * 2 ^ 288 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06AtanP4 * (q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201) (((1 * 2 ^ 360 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) = (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201 : Int) * ((1 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P06AtanP4 * (q11EdgeS001G038082P06AtanDown ^ 2)) = q11EdgeS001G038082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06AtanDown ^ 2) 4 q11EdgeS001G038082P06AtanP4 q11EdgeS001G038082P06AtanP5 q11EdgeS001G038082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_523dfafb26400ee9 : q11EdgeS001G038082P06AtanP6 = N3.frac (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041) (((1 * 2 ^ 432 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanP6_exact : (q11EdgeS001G038082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P06AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P06AtanP6 = N3.frac (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_523dfafb26400ee9
  have hBridge2 : q11EdgeS001G038082P06AtanP5 = N3.frac (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201) (((1 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_8251be134b17d38a
  have hBridge3 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hInt4 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (6765250529 : Int) * (6765250529 : Int) * (((1 * 2 ^ 72 : Nat) : Int) : Int) = (45768614720134779841 : Int) * 68719476736 * 68719476736 := rfl
  have hBridge8 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P06AtanDown ^ 2) = (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanDown) := pow_two q11EdgeS001G038082P06AtanDown
  have hBridge10 : (q11EdgeS001G038082P06AtanDown ^ 2) = N3.frac (45768614720134779841) (((1 * 2 ^ 72 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 72 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 72 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (200834740341547882094046208478341084824739763522803048887740476263375581001032474662409869196395201 : Int) * (45768614720134779841 : Int) * (((1 * 2 ^ 432 : Nat) : Int) : Int) = (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041 : Int) * ((1 * 2 ^ 360 : Nat) : Int) * ((1 * 2 ^ 72 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P06AtanP5 * (q11EdgeS001G038082P06AtanDown ^ 2)) = N3.frac (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041) (((1 * 2 ^ 432 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041 : Int) * ((1 * 2 ^ 432 : Nat) : Int) = (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041 : Int) * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P06AtanP5 * (q11EdgeS001G038082P06AtanDown ^ 2)) = q11EdgeS001G038082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P06AtanDown ^ 2) 5 q11EdgeS001G038082P06AtanP5 q11EdgeS001G038082P06AtanP6 q11EdgeS001G038082P06AtanP5_exact hBridge19
def q11EdgeS001G038082P06AtanSeries : QI := ⟨((3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Rat) / (45045 * 2 ^ 468)), ((3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS001G038082P06AtanShifted : QI := ⟨((3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Rat) / (45045 * 2 ^ 468)), ((3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Rat) / (45045 * 2 ^ 468))⟩
def q11EdgeS001G038082P06AtanPositive : QI := ⟨((964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267 : Rat) / (859165191650390625 * 2 ^ 468)), ((964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469 : Rat) / (859165191650390625 * 2 ^ 468))⟩
def q11EdgeS001G038082P06AtanValue : QI := ⟨((404803123545 : Rat) / 274877906944), ((809606247091 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_27c7cd797386f8b9 : q11EdgeS001G038082P06AtanSeries.lo = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9388dc45c6aa3a4b : q11EdgeS001G038082P06AtanSeries.hi = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanSeries_exact : atser q11EdgeS001G038082P06AtanRatio = q11EdgeS001G038082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P06AtanRatio q11EdgeS001G038082P06AtanDown q11EdgeS001G038082P06AtanUp q11EdgeS001G038082P06AtanH0 q11EdgeS001G038082P06AtanP6 q11EdgeS001G038082P06AtanSeries
    q11EdgeS001G038082P06AtanDown_exact q11EdgeS001G038082P06AtanUp_exact q11EdgeS001G038082P06AtanH0_exact q11EdgeS001G038082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P06AtanDown = N3.frac (6765250529) (68719476736) := rfl
  have hBridge5 : q11EdgeS001G038082P06AtanUp = N3.frac (108244008465) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G038082P06AtanH0 = N3.frac (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773) (((3465 * 2 ^ 360 : Nat) : Int)) := root158SharedFracBridge_2b0421cbd8c55028
  have hBridge7 : q11EdgeS001G038082P06AtanP6 = N3.frac (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041) (((1 * 2 ^ 432 : Nat) : Int)) := root158SharedFracBridge_523dfafb26400ee9
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (68719476736 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 68719476735 rfl
  have hInt10 : (0 : Int) * 68719476736 ≤ (6765250529 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6765250529 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 360 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 360 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (6765250529 : Int) * (8111562003963266870900333022480221546962653598582039583712677319801418917888494541579801539748175703402100464773 : Int) * (((3465 * 2 ^ 396 : Nat) : Int) : Int) = (54876749138328791294926652686610487712626290601050896943611130021792851509195745260436364862496360204226007269016684114917 : Int) * 68719476736 * ((3465 * 2 ^ 360 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanH0) = N3.frac (54876749138328791294926652686610487712626290601050896943611130021792851509195745260436364862496360204226007269016684114917) (((3465 * 2 ^ 396 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 432 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 432 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (6765250529 : Int) * (9191927853110614698364897830964512871115716624295528617178299384251147101732449289962601147746244098273079662963943041 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (62185694770786420383628300485963623281542910712729419229700128396625447198852269375385161805006285043605080176325957366051118689 : Int) * 68719476736 * ((1 * 2 ^ 432 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanP6) = N3.frac (62185694770786420383628300485963623281542910712729419229700128396625447198852269375385161805006285043605080176325957366051118689) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (62185694770786420383628300485963623281542910712729419229700128396625447198852269375385161805006285043605080176325957366051118689 : Int) * 1 * (((13 * 2 ^ 468 : Nat) : Int) : Int) = (62185694770786420383628300485963623281542910712729419229700128396625447198852269375385161805006285043605080176325957366051118689 : Int) * ((1 * 2 ^ 468 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanP6) / (13 : Rat)) = N3.frac (62185694770786420383628300485963623281542910712729419229700128396625447198852269375385161805006285043605080176325957366051118689) (((13 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((54876749138328791294926652686610487712626290601050896943611130021792851509195745260436364862496360204226007269016684114917 : Int) * ((13 * 2 ^ 468 : Nat) : Int) - (62185694770786420383628300485963623281542910712729419229700128396625447198852269375385161805006285043605080176325957366051118689 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanH0) - ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanP6) / (13 : Rat))) = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 396 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 396 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((54876749138328791294926652686610487712626290601050896943611130021792851509195745260436364862496360204226007269016684114917 : Int) * ((13 * 2 ^ 468 : Nat) : Int) + (62185694770786420383628300485963623281542910712729419229700128396625447198852269375385161805006285043605080176325957366051118689 : Int) * ((3465 * 2 ^ 396 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3368925570656179854027404224200605652462127573359699357771513531590480568216311747049056164630245365202032722752023903541350597617977567248199401 : Int) * ((3465 * 2 ^ 396 : Nat) : Int) * ((13 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanH0) + ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanP6) / (13 : Rat))) = N3.frac (3368925570656179854027404224200605652462127573359699357771513531590480568216311747049056164630245365202032722752023903541350597617977567248199401) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((108244008465 : Int) * 68719476736 - (6765250529 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := rfl
  have hBridge43 : (q11EdgeS001G038082P06AtanUp - q11EdgeS001G038082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((3368925570656179854027404224200605652462127573359699357771513531590480568216311747049056164630245365202032722752023903541350597617977567248199401 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 468 : Nat) : Int)) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanH0) + ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P06AtanUp - q11EdgeS001G038082P06AtanDown)) = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P06AtanSeries.lo = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_27c7cd797386f8b9
  have hBridge52 : q11EdgeS001G038082P06AtanSeries.hi = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9388dc45c6aa3a4b
  have hInt53 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanH0) - ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanP6) / (13 : Rat))) = q11EdgeS001G038082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanH0) + ((q11EdgeS001G038082P06AtanDown * q11EdgeS001G038082P06AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P06AtanUp - q11EdgeS001G038082P06AtanDown)) = q11EdgeS001G038082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_b89b744b092d40b0 : q11EdgeS001G038082P06AtanShifted.lo = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_efe36f999873b173 : q11EdgeS001G038082P06AtanShifted.hi = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanShifted_exact : atanS q11EdgeS001G038082P06AtanReduced = q11EdgeS001G038082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P06AtanReduced q11EdgeS001G038082P06AtanRatio q11EdgeS001G038082P06AtanIndex q11EdgeS001G038082P06AtanSeries q11EdgeS001G038082P06AtanShifted
    q11EdgeS001G038082P06AtanIndex_exact q11EdgeS001G038082P06AtanRatio_exact q11EdgeS001G038082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P06AtanSeries.lo = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_27c7cd797386f8b9
  have hBridge5 : q11EdgeS001G038082P06AtanSeries.hi = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_9388dc45c6aa3a4b
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P06AtanSeries.lo) = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) + (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * 1) * (((45045 * 2 ^ 468 : Nat) : Int) : Int) = (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * 1 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P06AtanSeries.hi) = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P06AtanShifted.lo = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b89b744b092d40b0
  have hBridge17 : q11EdgeS001G038082P06AtanShifted.hi = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efe36f999873b173
  have hInt18 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P06AtanSeries.lo) = q11EdgeS001G038082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) = (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P06AtanSeries.hi) = q11EdgeS001G038082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_7dccecbec8de5ccc : q11EdgeS001G038082P06AtanPositive.lo = N3.frac (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_457d70a48ee602d1 : q11EdgeS001G038082P06AtanPositive.hi = N3.frac (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS001G038082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P06AtanPositive_exact : atanP q11EdgeS001G038082P06AtanMagnitude = q11EdgeS001G038082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P06AtanMagnitude q11EdgeS001G038082P06AtanReduced q11EdgeS001G038082P06AtanShifted q11EdgeS001G038082P06AtanPositive
    q11EdgeS001G038082P06AtanReduced_exact q11EdgeS001G038082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P06AtanMagnitude = N3.frac (1752775400500456863441) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (1 : Int) * 172556097175000000000 < (1752775400500456863441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1580219303325456863440 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P06AtanShifted.lo = N3.frac (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b89b744b092d40b0
  have hBridge24 : q11EdgeS001G038082P06AtanShifted.hi = N3.frac (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921) (((45045 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_efe36f999873b173
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3368925570687403580620322250538033069193308874715022934786589445997619131393508151251582266177704276982772964575873150315789703591236602482994921 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267 : Int) * 100000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P06AtanShifted.hi) = N3.frac (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 468 : Nat) : Int) - (3368925570655748907162642674307347108339759845450358265400274316715218746326523132699968118403473946030724029196671720335728658733430832995684631 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) = (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469 : Int) * 200000000000000000000 * ((45045 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P06AtanShifted.lo) = N3.frac (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P06AtanPositive.lo = N3.frac (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7dccecbec8de5ccc
  have hBridge46 : q11EdgeS001G038082P06AtanPositive.hi = N3.frac (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_457d70a48ee602d1
  have hInt47 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P06AtanShifted.hi) = q11EdgeS001G038082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) = (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P06AtanShifted.lo) = q11EdgeS001G038082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P06AtanValue_exact : atanI q11EdgeS001G038082P06AtanArgument = q11EdgeS001G038082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P06AtanArgument q11EdgeS001G038082P06AtanMagnitude q11EdgeS001G038082P06AtanPositive q11EdgeS001G038082P06AtanValue
    q11EdgeS001G038082P06AtanMagnitude_exact q11EdgeS001G038082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P06AtanArgument = N3.frac (1752775400500456863441) (172556097175000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (172556097175000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 172556097174999999999 rfl
  have hInt7 : (0 : Int) * 172556097175000000000 ≤ (1752775400500456863441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1752775400500456863441 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P06AtanPositive.lo = N3.frac (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_7dccecbec8de5ccc
  have hBridge10 : q11EdgeS001G038082P06AtanPositive.hi = N3.frac (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469) (((859165191650390625 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_457d70a48ee602d1
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1619212494180 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) ≤ (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 470087445760423958420393719833872852533756599077494444303997108912395813399762320706453088651812345233173678228206000190634862989502916621387819506099596296192 rfl
  have hInt13 : (964314426691734437299406325381721024094539280381928850767534381812796159388447723647135721660781667456358835818140692332407418986314988603540597269323723430267 : Int) * 1099511627776 < ((1619212494180 : Int)+1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 184721560957488289275492098692430432465438902765710396203597411529442121261597868418112428936217250980517277486879199509686459617716026969012180493900403703807 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P06AtanPositive.lo) = N3.frac (1619212494180) 1099511627776 := root129_rdn_cert (1619212494180 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 468) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1619212494182 : Int)-1) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) < (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 479125060153558681531850216669141714469510816369392509255244724466074101299865935275604805604267261662984988895467349223196681305933090022310464283618725330943 rfl
  have hInt17 : (964314426692338202284096683133333617728449255839624314286232964174352889177743070413003323271310574018590262789992000400681017595338675281045161989354447054469 : Int) * 1099511627776 ≤ (1619212494182 : Int) * ((859165191650390625 * 2 ^ 468 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 175683946564353566164035601857161570529684685473812331252349795975763833361494253848960711983762334550705966819617850477124641301285853568089535716381274669056 rfl
  have hBridge18 : (rup q11EdgeS001G038082P06AtanPositive.hi) = N3.frac (1619212494182) 1099511627776 := root129_rup_cert (1619212494182 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P06AtanValue.lo = N3.frac (404803123545) (274877906944) := rfl
  have hBridge20 : q11EdgeS001G038082P06AtanValue.hi = N3.frac (809606247091) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1619212494180 : Int) * 274877906944 = (404803123545 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P06AtanPositive.lo) = q11EdgeS001G038082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1619212494182 : Int) * 549755813888 = (809606247091 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P06AtanPositive.hi) = q11EdgeS001G038082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P06 : EV := ⟨⟨((-198077423353 : Rat) / 274877906944), ((-792309693409 : Rat) / 1099511627776)⟩, ⟨((746023578665 : Rat) / 2199023255552), ((746023578667 : Rat) / 2199023255552)⟩, ⟨((404803123545 : Rat) / 274877906944), ((809606247091 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G038082P06AtU_exact : edge q11EdgeS001G038082P06U q11EdgeS001G038082Y = q11EdgeS001G038082P06 := by
  refine q11Edge082_exact q11EdgeS001G038082P06U q11EdgeS001G038082Y q11EdgeS001G038082P06LogArgument q11EdgeS001G038082P06AtanArgument q11EdgeS001G038082P06LogValue q11EdgeS001G038082P06AtanValue q11EdgeS001G038082P06
    q11EdgeS001G038082P06LogArgument_exact q11EdgeS001G038082P06AtanArgument_exact q11EdgeS001G038082P06LogValue_exact q11EdgeS001G038082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P06U = N3.frac (1752775400500456863441) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (1752775400500456863441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1752775400500456863441 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P06LogValue.lo = N3.frac (746023578665) (1099511627776) := rfl
  have hBridge25 : q11EdgeS001G038082P06LogValue.hi = N3.frac (746023578667) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (746023578665 : Int) * (2199023255552 : Int) = (746023578665 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.lo) = N3.frac (746023578665) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (746023578667 : Int) * (2199023255552 : Int) = (746023578667 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.hi) = N3.frac (746023578667) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P06AtanValue.lo = N3.frac (404803123545) (274877906944) := rfl
  have hBridge37 : q11EdgeS001G038082P06AtanValue.hi = N3.frac (809606247091) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((746023578665 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452999676887 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.lo) - (1 : Rat)) = N3.frac (-1452999676887) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1752775400500456863441 : Int) * (-1452999676887 : Int) * (2758767780794930184396304547840000 : Int) = (-2546782090582645840675654482988167 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.lo) - (1 : Rat))) = N3.frac (-2546782090582645840675654482988167) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (404803123545 : Int) * (1077643664373019603279806464 : Int) = (218285147259920470266796875 : Int) * 250908468005484809 * 274877906944 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.lo) = N3.frac (218285147259920470266796875) (1077643664373019603279806464) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1077643664373019603279806464 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (212212906214994629568946503680000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-2546782090582645840675654482988167 : Int) * 1077643664373019603279806464 + (218285147259920470266796875 : Int) * 2758767780794930184396304547840000) * (212212906214994629568946503680000 : Int) = (-152920931815173033599434960229859 : Int) * 2758767780794930184396304547840000 * 1077643664373019603279806464 := rfl
  have hBridge57 : ((q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.lo)) = N3.frac (-152920931815173033599434960229859) (212212906214994629568946503680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((746023578667 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1452999676885 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.hi) - (1 : Rat)) = N3.frac (-1452999676885) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1752775400500456863441 : Int) * (-1452999676885 : Int) * (551753556158986036879260909568000 : Int) = (-509356418115828057974930713852257 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.hi) - (1 : Rat))) = N3.frac (-509356418115828057974930713852257) (551753556158986036879260909568000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (809606247091 : Int) * (2155287328746039206559612928 : Int) = (436570294520380178337265625 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.hi) = N3.frac (436570294520380178337265625) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (551753556158986036879260909568000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (42442581242998925913789300736000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-509356418115828057974930713852257 : Int) * 2155287328746039206559612928 + (436570294520380178337265625 : Int) * 551753556158986036879260909568000) * (42442581242998925913789300736000 : Int) = (-30584186362970056332353131834789 : Int) * 551753556158986036879260909568000 * 2155287328746039206559612928 := rfl
  have hBridge77 : ((q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.hi)) = N3.frac (-30584186362970056332353131834789) (42442581242998925913789300736000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (212212906214994629568946503680000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-792309693412 : Int) * 212212906214994629568946503680000 ≤ (-152920931815173033599434960229859 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 148295762983840570356037547196416 rfl
  have hInt80 : (-152920931815173033599434960229859 : Int) * 1099511627776 < ((-792309693412 : Int)+1) * 212212906214994629568946503680000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 63917143231154059212908956483583 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.lo))) = N3.frac (-792309693412) 1099511627776 := root129_rdn_cert (-792309693412 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (42442581242998925913789300736000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-792309693409 : Int)-1) * 42442581242998925913789300736000 < (-30584186362970056332353131834789 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 15747891781696521358068454260735 rfl
  have hInt84 : (-30584186362970056332353131834789 : Int) * 1099511627776 ≤ (-792309693409 : Int) * 42442581242998925913789300736000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26694689461302404555720846475264 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.hi))) = N3.frac (-792309693409) 1099511627776 := root129_rup_cert (-792309693409 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P06.g.lo = N3.frac (-198077423353) (274877906944) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-792309693412 : Int) * 274877906944 = (-198077423353 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.lo))) = q11EdgeS001G038082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P06.g.hi = N3.frac (-792309693409) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-792309693409 : Int) * 1099511627776 = (-792309693409 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P06AtanValue.hi))) = q11EdgeS001G038082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P06.l.lo = N3.frac (746023578665) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (746023578665 : Int) * 2199023255552 = (746023578665 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.lo) = q11EdgeS001G038082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P06.l.hi = N3.frac (746023578667) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (746023578667 : Int) * 2199023255552 = (746023578667 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P06LogValue.hi) = q11EdgeS001G038082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P06.a.lo = N3.frac (404803123545) (274877906944) := rfl
  have hInt107 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (404803123545 : Int) * 274877906944 = (404803123545 : Int) * 274877906944 := rfl
  have hBridge110 : q11EdgeS001G038082P06AtanValue.lo = q11EdgeS001G038082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P06.a.hi = N3.frac (809606247091) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (809606247091 : Int) * 549755813888 = (809606247091 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G038082P06AtanValue.hi = q11EdgeS001G038082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P06_exact : edge (q11EdgeS001G038082X - pinnedEdge 6) q11EdgeS001G038082Y = q11EdgeS001G038082P06 := by
  rw [q11EdgeS001G038082P06U_exact]
  exact q11EdgeS001G038082P06AtU_exact

end Li2Lean.P0.Q11Data
end
