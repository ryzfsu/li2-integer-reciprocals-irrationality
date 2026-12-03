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
def q11EdgeS001G038082P08U : Rat := ((1439139815493600852191 : Rat) / 1254542340027424045000)
def q11EdgeS001G038082P08LogArgument : Rat := ((2100899015211223546436262970613681429500481 : Rat) / 1573876482921484851173882678244162025000000)
def q11EdgeS001G038082P08AtanArgument : Rat := ((205591402213371550313 : Rat) / 24650871025000000000)
theorem q11EdgeS001G038082P08U_exact : q11EdgeS001G038082X - pinnedEdge 8 = q11EdgeS001G038082P08U := by
  have hBridge1 : q11EdgeS001G038082X = N3.frac (3007317740527880908441) (1254542340027424045000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((3007317740527880908441 : Int) * 32 - (40 : Int) * 1254542340027424045000) * (1254542340027424045000 : Int) = (1439139815493600852191 : Int) * 1254542340027424045000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G038082X - pinnedEdge 8) = N3.frac (1439139815493600852191) (1254542340027424045000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G038082P08U = N3.frac (1439139815493600852191) (1254542340027424045000) := rfl
  have hInt9 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1439139815493600852191 : Int) * 1254542340027424045000 = (1439139815493600852191 : Int) * 1254542340027424045000 := rfl
  have hBridge12 : (q11EdgeS001G038082X - pinnedEdge 8) = q11EdgeS001G038082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G038082P08LogArgument_exact : q11EdgeS001G038082P08U ^ 2 + q11EdgeS001G038082Y ^ 2 = q11EdgeS001G038082P08LogArgument := by
  have hBridge1 : q11EdgeS001G038082P08U = N3.frac (1439139815493600852191) (1254542340027424045000) := rfl
  have hInt2 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1439139815493600852191 : Int) * (1439139815493600852191 : Int) * (1573876482921484851173882678244162025000000 : Int) = (2071123408538955503455637970613681429500481 : Int) * 1254542340027424045000 * 1254542340027424045000 := rfl
  have hBridge6 : (q11EdgeS001G038082P08U * q11EdgeS001G038082P08U) = N3.frac (2071123408538955503455637970613681429500481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08U ^ 2) = (q11EdgeS001G038082P08U * q11EdgeS001G038082P08U) := pow_two q11EdgeS001G038082P08U
  have hBridge8 : (q11EdgeS001G038082P08U ^ 2) = N3.frac (2071123408538955503455637970613681429500481) (1573876482921484851173882678244162025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((2071123408538955503455637970613681429500481 : Int) * 62955059316859394046955307129766481 + (1191024266890721719225000000000000 : Int) * 1573876482921484851173882678244162025000000) * (1573876482921484851173882678244162025000000 : Int) = (2100899015211223546436262970613681429500481 : Int) * 1573876482921484851173882678244162025000000 * 62955059316859394046955307129766481 := rfl
  have hBridge21 : ((q11EdgeS001G038082P08U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = N3.frac (2100899015211223546436262970613681429500481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G038082P08LogArgument = N3.frac (2100899015211223546436262970613681429500481) (1573876482921484851173882678244162025000000) := rfl
  have hInt23 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2100899015211223546436262970613681429500481 : Int) * 1573876482921484851173882678244162025000000 = (2100899015211223546436262970613681429500481 : Int) * 1573876482921484851173882678244162025000000 := rfl
  have hBridge26 : ((q11EdgeS001G038082P08U ^ 2) + (q11EdgeS001G038082Y ^ 2)) = q11EdgeS001G038082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G038082P08AtanArgument_exact : q11EdgeS001G038082P08U / q11EdgeS001G038082Y = q11EdgeS001G038082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G038082P08U = N3.frac (1439139815493600852191) (1254542340027424045000) := rfl
  have hBridge2 : q11EdgeS001G038082Y = N3.frac (34511219435000000) (250908468005484809) := rfl
  have hInt3 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (34511219435000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1439139815493600852191 : Int) * 250908468005484809 * (24650871025000000000 : Int) = (205591402213371550313 : Int) * 1254542340027424045000 * (34511219435000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G038082P08U / q11EdgeS001G038082Y) = N3.frac (205591402213371550313) (24650871025000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G038082P08AtanArgument = N3.frac (205591402213371550313) (24650871025000000000) := rfl
  have hInt10 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (205591402213371550313 : Int) * 24650871025000000000 = (205591402213371550313 : Int) * 24650871025000000000 := rfl
  have hBridge13 : (q11EdgeS001G038082P08U / q11EdgeS001G038082Y) = q11EdgeS001G038082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G038082P08LogK : Int := 1
def q11EdgeS001G038082P08LogDown : Rat := ((733845038373 : Rat) / 1099511627776)
def q11EdgeS001G038082P08LogUp : Rat := ((366922519187 : Rat) / 549755813888)
def q11EdgeS001G038082P08LogY : Rat := ((-365666589403 : Rat) / 1833356666149)
theorem q11EdgeS001G038082P08LogK_exact : logRed q11EdgeS001G038082P08LogArgument = q11EdgeS001G038082P08LogK := by
  have hBridge1 : q11EdgeS001G038082P08LogArgument = N3.frac (2100899015211223546436262970613681429500481) (1573876482921484851173882678244162025000000) := rfl
  have hInt2 : (1573876482921484851173882678244162025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-416683434198530096406915037343497463502079 : Int) * 2100899015211223546436262970613681429500481 + (556212527515219030106446978954279164058875 : Int) * 1573876482921484851173882678244162025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G038082P08LogArgument.num = (2100899015211223546436262970613681429500481 : Int) ∧ q11EdgeS001G038082P08LogArgument.den = (1573876482921484851173882678244162025000000 : Nat) := N3.canonical hInt2 (-416683434198530096406915037343497463502079) (556212527515219030106446978954279164058875) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2100899015211223546436262970613681429500481 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (2100899015211223546436262970613681429500481 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 2100899015211223546436262970613681429500481 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1573876482921484851173882678244162025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1573876482921484851173882678244162025000000 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1573876482921484851173882678244162025000000 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2100899015211223546436262970613681429500481 : Int) * 1 * (1573876482921484851173882678244162025000000 : Int) = (2100899015211223546436262970613681429500481 : Int) * 1573876482921484851173882678244162025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G038082P08LogArgument / pow2z (0 : Int)) = N3.frac (2100899015211223546436262970613681429500481) (1573876482921484851173882678244162025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt41 : (4 : Int) * 1573876482921484851173882678244162025000000 < (2100899015211223546436262970613681429500481 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7191113947731234613258198864396188501442 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G038082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (140 : Int) - 140 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G038082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G038082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2100899015211223546436262970613681429500481 : Int) - (Nat.log2 1573876482921484851173882678244162025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G038082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G038082P08LogDown_exact : rdn (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK) = q11EdgeS001G038082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogArgument = N3.frac (2100899015211223546436262970613681429500481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3147752965842969702347765356488324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2100899015211223546436262970613681429500481 : Int) * 1 * (3147752965842969702347765356488324050000000 : Int) = (2100899015211223546436262970613681429500481 : Int) * 1573876482921484851173882678244162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK) = N3.frac (2100899015211223546436262970613681429500481) (3147752965842969702347765356488324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3147752965842969702347765356488324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (733845038373 : Int) * 3147752965842969702347765356488324050000000 ≤ (2100899015211223546436262970613681429500481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 129126495082766430867935207267680234960256 rfl
  have hInt18 : (2100899015211223546436262970613681429500481 : Int) * 1099511627776 < ((733845038373 : Int)+1) * 3147752965842969702347765356488324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3018626470760203271479830149220643815039743 rfl
  have hBridge19 : (rdn (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK)) = N3.frac (733845038373) 1099511627776 := root129_rdn_cert (733845038373 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P08LogDown = N3.frac (733845038373) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733845038373 : Int) * 1099511627776 = (733845038373 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK)) = q11EdgeS001G038082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P08LogUp_exact : rup (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK) = q11EdgeS001G038082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G038082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G038082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G038082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogArgument = N3.frac (2100899015211223546436262970613681429500481) (1573876482921484851173882678244162025000000) := rfl
  have hInt10 : (1573876482921484851173882678244162025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3147752965842969702347765356488324050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2100899015211223546436262970613681429500481 : Int) * 1 * (3147752965842969702347765356488324050000000 : Int) = (2100899015211223546436262970613681429500481 : Int) * 1573876482921484851173882678244162025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK) = N3.frac (2100899015211223546436262970613681429500481) (3147752965842969702347765356488324050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3147752965842969702347765356488324050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((733845038374 : Int)-1) * 3147752965842969702347765356488324050000000 < (2100899015211223546436262970613681429500481 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 129126495082766430867935207267680234960255 rfl
  have hInt18 : (2100899015211223546436262970613681429500481 : Int) * 1099511627776 ≤ (733845038374 : Int) * 3147752965842969702347765356488324050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3018626470760203271479830149220643815039744 rfl
  have hBridge19 : (rup (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK)) = N3.frac (733845038374) 1099511627776 := root129_rup_cert (733845038374 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G038082P08LogUp = N3.frac (366922519187) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (733845038374 : Int) * 549755813888 = (366922519187 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G038082P08LogArgument / pow2z q11EdgeS001G038082P08LogK)) = q11EdgeS001G038082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G038082P08LogY_exact : logCoordinate q11EdgeS001G038082P08LogDown = q11EdgeS001G038082P08LogY := by
  have hBridge1 : q11EdgeS001G038082P08LogDown = N3.frac (733845038373) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((733845038373 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365666589403 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G038082P08LogDown - (1 : Rat)) = N3.frac (-365666589403) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((733845038373 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833356666149 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G038082P08LogDown + (1 : Rat)) = N3.frac (1833356666149) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365666589403 : Int) * 1099511627776 * (1833356666149 : Int) = (-365666589403 : Int) * 1099511627776 * (1833356666149 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G038082P08LogDown - (1 : Rat)) / (q11EdgeS001G038082P08LogDown + (1 : Rat))) = N3.frac (-365666589403) (1833356666149) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G038082P08LogDown = ((q11EdgeS001G038082P08LogDown - (1 : Rat)) / (q11EdgeS001G038082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G038082P08LogDown = N3.frac (-365666589403) (1833356666149) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt23 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365666589403 : Int) * 1833356666149 = (-365666589403 : Int) * 1833356666149 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G038082P08LogDown = q11EdgeS001G038082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G038082P08LogH0 : Rat := ((1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668 : Rat) / 1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465)
def q11EdgeS001G038082P08LogH1 : Rat := ((151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267 : Rat) / 442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465)
def q11EdgeS001G038082P08LogH2 : Rat := ((27087356659806869492485407876790090400418559480495031964047128730365224028768 : Rat) / 131578524188860146758780984772006068659060384710790717959809896151265741432465)
def q11EdgeS001G038082P08LogH3 : Rat := ((1154199334249695225324754565649883292474311506314495 : Rat) / 7829266614877370776185911687824054306242325247137893)
def q11EdgeS001G038082P08LogH4 : Rat := ((38176571809893333994459892 : Rat) / 332758469865984608406529899)
def q11EdgeS001G038082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P08LogP1 : Rat := ((133712054605622191896409 : Rat) / 3361196665312975842490201)
def q11EdgeS001G038082P08LogP2 : Rat := ((17878913546856890819680244545582847027787095281 : Rat) / 11297643022911068941105211670741781105688781020401)
def q11EdgeS001G038082P08LogP3 : Rat := ((2390626264466526926527059516699153367143639106563850020936582964745929 : Rat) / 37973600054505092859677051882252833667838494866029067232268368297623590601)
def q11EdgeS001G038082P08LogP4 : Rat := ((319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961 : Rat) / 127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801)
def q11EdgeS001G038082P08LogP5 : Rat := ((42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049 : Rat) / 429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001)
def q11EdgeS001G038082P08LogP6 : Rat := ((5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041 : Rat) / 1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201)
theorem q11EdgeS001G038082P08LogH6_exact : hsum (q11EdgeS001G038082P08LogY ^ 2) 6 0 = q11EdgeS001G038082P08LogH6 := by
  have hBridge1 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt2 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge6 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge8 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G038082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G038082P08LogH5_exact : hsum (q11EdgeS001G038082P08LogY ^ 2) 5 1 = q11EdgeS001G038082P08LogH5 := by
  have hBridge1 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt2 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge6 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge8 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133712054605622191896409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3361196665312975842490201 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH6)) = q11EdgeS001G038082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 5 0 q11EdgeS001G038082P08LogH6 q11EdgeS001G038082P08LogH5 q11EdgeS001G038082P08LogH6_exact hBridge32
theorem q11EdgeS001G038082P08LogH4_exact : hsum (q11EdgeS001G038082P08LogY ^ 2) 4 2 = q11EdgeS001G038082P08LogH4 := by
  have hBridge1 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt2 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge6 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge8 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogH4 = N3.frac (38176571809893333994459892) (332758469865984608406529899) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36973163318442734267392211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133712054605622191896409 : Int) * (1 : Int) * (36973163318442734267392211 : Int) = (133712054605622191896409 : Int) * 3361196665312975842490201 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH5) = N3.frac (133712054605622191896409) (36973163318442734267392211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36973163318442734267392211 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332758469865984608406529899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36973163318442734267392211 + (133712054605622191896409 : Int) * 9) * (332758469865984608406529899 : Int) = (38176571809893333994459892 : Int) * 9 * 36973163318442734267392211 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH5)) = N3.frac (38176571809893333994459892) (332758469865984608406529899) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332758469865984608406529899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332758469865984608406529899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38176571809893333994459892 : Int) * 332758469865984608406529899 = (38176571809893333994459892 : Int) * 332758469865984608406529899 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH5)) = q11EdgeS001G038082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 4 1 q11EdgeS001G038082P08LogH5 q11EdgeS001G038082P08LogH4 q11EdgeS001G038082P08LogH5_exact hBridge32
theorem q11EdgeS001G038082P08LogH3_exact : hsum (q11EdgeS001G038082P08LogY ^ 2) 3 3 = q11EdgeS001G038082P08LogH3 := by
  have hBridge1 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt2 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge6 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge8 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogH3 = N3.frac (1154199334249695225324754565649883292474311506314495) (7829266614877370776185911687824054306242325247137893) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P08LogH4 = N3.frac (38176571809893333994459892) (332758469865984608406529899) := rfl
  have hInt19 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332758469865984608406529899 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1118466659268195825169415955403436329463189321019699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133712054605622191896409 : Int) * (38176571809893333994459892 : Int) * (1118466659268195825169415955403436329463189321019699 : Int) = (5104667854499914307905515749492423287303169327828 : Int) * 3361196665312975842490201 * 332758469865984608406529899 := rfl
  have hBridge23 : ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH4) = N3.frac (5104667854499914307905515749492423287303169327828) (1118466659268195825169415955403436329463189321019699) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1118466659268195825169415955403436329463189321019699 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (7829266614877370776185911687824054306242325247137893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1118466659268195825169415955403436329463189321019699 + (5104667854499914307905515749492423287303169327828 : Int) * 7) * (7829266614877370776185911687824054306242325247137893 : Int) = (1154199334249695225324754565649883292474311506314495 : Int) * 7 * 1118466659268195825169415955403436329463189321019699 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH4)) = N3.frac (1154199334249695225324754565649883292474311506314495) (7829266614877370776185911687824054306242325247137893) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7829266614877370776185911687824054306242325247137893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (7829266614877370776185911687824054306242325247137893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1154199334249695225324754565649883292474311506314495 : Int) * 7829266614877370776185911687824054306242325247137893 = (1154199334249695225324754565649883292474311506314495 : Int) * 7829266614877370776185911687824054306242325247137893 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH4)) = q11EdgeS001G038082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 3 2 q11EdgeS001G038082P08LogH4 q11EdgeS001G038082P08LogH3 q11EdgeS001G038082P08LogH4_exact hBridge32
theorem q11EdgeS001G038082P08LogH2_exact : hsum (q11EdgeS001G038082P08LogY ^ 2) 2 4 = q11EdgeS001G038082P08LogH2 := by
  have hBridge1 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt2 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge6 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge8 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogH2 = N3.frac (27087356659806869492485407876790090400418559480495031964047128730365224028768) (131578524188860146758780984772006068659060384710790717959809896151265741432465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P08LogH3 = N3.frac (1154199334249695225324754565649883292474311506314495) (7829266614877370776185911687824054306242325247137893) := rfl
  have hInt19 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (7829266614877370776185911687824054306242325247137893 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26315704837772029351756196954401213731812076942158143591961979230253148286493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133712054605622191896409 : Int) * (1154199334249695225324754565649883292474311506314495 : Int) * (26315704837772029351756196954401213731812076942158143591961979230253148286493 : Int) = (154330364406968028145842184477775333721296507667377674417029900022415148455 : Int) * 3361196665312975842490201 * 7829266614877370776185911687824054306242325247137893 := rfl
  have hBridge23 : ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH3) = N3.frac (154330364406968028145842184477775333721296507667377674417029900022415148455) (26315704837772029351756196954401213731812076942158143591961979230253148286493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26315704837772029351756196954401213731812076942158143591961979230253148286493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (131578524188860146758780984772006068659060384710790717959809896151265741432465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 26315704837772029351756196954401213731812076942158143591961979230253148286493 + (154330364406968028145842184477775333721296507667377674417029900022415148455 : Int) * 5) * (131578524188860146758780984772006068659060384710790717959809896151265741432465 : Int) = (27087356659806869492485407876790090400418559480495031964047128730365224028768 : Int) * 5 * 26315704837772029351756196954401213731812076942158143591961979230253148286493 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH3)) = N3.frac (27087356659806869492485407876790090400418559480495031964047128730365224028768) (131578524188860146758780984772006068659060384710790717959809896151265741432465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (131578524188860146758780984772006068659060384710790717959809896151265741432465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (131578524188860146758780984772006068659060384710790717959809896151265741432465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (27087356659806869492485407876790090400418559480495031964047128730365224028768 : Int) * 131578524188860146758780984772006068659060384710790717959809896151265741432465 = (27087356659806869492485407876790090400418559480495031964047128730365224028768 : Int) * 131578524188860146758780984772006068659060384710790717959809896151265741432465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH3)) = q11EdgeS001G038082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 2 3 q11EdgeS001G038082P08LogH3 q11EdgeS001G038082P08LogH2 q11EdgeS001G038082P08LogH3_exact hBridge32
theorem q11EdgeS001G038082P08LogH1_exact : hsum (q11EdgeS001G038082P08LogY ^ 2) 1 5 = q11EdgeS001G038082P08LogH1 := by
  have hBridge1 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt2 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge6 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge8 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogH1 = N3.frac (151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267) (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P08LogH2 = N3.frac (27087356659806869492485407876790090400418559480495031964047128730365224028768) (131578524188860146758780984772006068659060384710790717959809896151265741432465) := rfl
  have hInt19 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (131578524188860146758780984772006068659060384710790717959809896151265741432465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133712054605622191896409 : Int) * (27087356659806869492485407876790090400418559480495031964047128730365224028768 : Int) * (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) = (3621906112818060076142189687184268743045272632673247116098419243371872711859082194038283297091894112 : Int) * 3361196665312975842490201 * 131578524188860146758780984772006068659060384710790717959809896151265741432465 := rfl
  have hBridge23 : ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH2) = N3.frac (3621906112818060076142189687184268743045272632673247116098419243371872711859082194038283297091894112) (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 + (3621906112818060076142189687184268743045272632673247116098419243371872711859082194038283297091894112 : Int) * 3) * (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) = (151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267 : Int) * 3 * 442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH2)) = N3.frac (151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267) (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267 : Int) * 442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 = (151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267 : Int) * 442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH2)) = q11EdgeS001G038082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 1 4 q11EdgeS001G038082P08LogH2 q11EdgeS001G038082P08LogH1 q11EdgeS001G038082P08LogH2_exact hBridge32
theorem q11EdgeS001G038082P08LogH0_exact : hsum (q11EdgeS001G038082P08LogY ^ 2) 0 6 = q11EdgeS001G038082P08LogH0 := by
  have hBridge1 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt2 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge6 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge8 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G038082P08LogH0 = N3.frac (1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668) (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G038082P08LogH1 = N3.frac (151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267) (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465) := rfl
  have hInt19 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133712054605622191896409 : Int) * (151042338356284545042359190043537290656546526635149291254735865264205569636540884335055495705913819267 : Int) * (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) = (20196181394056382350561460578108153779310443168310275464678156548221994266297408302722909039221781723084725149901054812312203 : Int) * 3361196665312975842490201 * 442261296730399454898651001069059065740503762007428132415912338062501090774045406423051637226465775465 := rfl
  have hBridge23 : ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH1) = N3.frac (20196181394056382350561460578108153779310443168310275464678156548221994266297408302722909039221781723084725149901054812312203) (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 + (20196181394056382350561460578108153779310443168310275464678156548221994266297408302722909039221781723084725149901054812312203 : Int) * 1) * (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) = (1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668 : Int) * 1 * 1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH1)) = N3.frac (1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668) (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668 : Int) * 1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 = (1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668 : Int) * 1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G038082P08LogY ^ 2) * q11EdgeS001G038082P08LogH1)) = q11EdgeS001G038082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 0 5 q11EdgeS001G038082P08LogH1 q11EdgeS001G038082P08LogH0 q11EdgeS001G038082P08LogH1_exact hBridge32
theorem q11EdgeS001G038082P08LogP0_exact : (q11EdgeS001G038082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P08LogP0 := by
  have hBridge1 : q11EdgeS001G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G038082P08LogP1_exact : (q11EdgeS001G038082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P08LogP1 := by
  have hBridge1 : q11EdgeS001G038082P08LogP1 = N3.frac (133712054605622191896409) (3361196665312975842490201) := rfl
  have hBridge2 : q11EdgeS001G038082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt4 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge8 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge10 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133712054605622191896409 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1 * 3361196665312975842490201 := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogP0 * (q11EdgeS001G038082P08LogY ^ 2)) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133712054605622191896409 : Int) * 3361196665312975842490201 = (133712054605622191896409 : Int) * 3361196665312975842490201 := rfl
  have hBridge19 : (q11EdgeS001G038082P08LogP0 * (q11EdgeS001G038082P08LogY ^ 2)) = q11EdgeS001G038082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 0 q11EdgeS001G038082P08LogP0 q11EdgeS001G038082P08LogP1 q11EdgeS001G038082P08LogP0_exact hBridge19
theorem q11EdgeS001G038082P08LogP2_exact : (q11EdgeS001G038082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P08LogP2 := by
  have hBridge1 : q11EdgeS001G038082P08LogP2 = N3.frac (17878913546856890819680244545582847027787095281) (11297643022911068941105211670741781105688781020401) := rfl
  have hBridge2 : q11EdgeS001G038082P08LogP1 = N3.frac (133712054605622191896409) (3361196665312975842490201) := rfl
  have hBridge3 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt4 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge8 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge10 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge9.trans hBridge8
  have hInt11 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11297643022911068941105211670741781105688781020401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133712054605622191896409 : Int) * (133712054605622191896409 : Int) * (11297643022911068941105211670741781105688781020401 : Int) = (17878913546856890819680244545582847027787095281 : Int) * 3361196665312975842490201 * 3361196665312975842490201 := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogP1 * (q11EdgeS001G038082P08LogY ^ 2)) = N3.frac (17878913546856890819680244545582847027787095281) (11297643022911068941105211670741781105688781020401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11297643022911068941105211670741781105688781020401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11297643022911068941105211670741781105688781020401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17878913546856890819680244545582847027787095281 : Int) * 11297643022911068941105211670741781105688781020401 = (17878913546856890819680244545582847027787095281 : Int) * 11297643022911068941105211670741781105688781020401 := rfl
  have hBridge19 : (q11EdgeS001G038082P08LogP1 * (q11EdgeS001G038082P08LogY ^ 2)) = q11EdgeS001G038082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 1 q11EdgeS001G038082P08LogP1 q11EdgeS001G038082P08LogP2 q11EdgeS001G038082P08LogP1_exact hBridge19
theorem q11EdgeS001G038082P08LogP3_exact : (q11EdgeS001G038082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P08LogP3 := by
  have hBridge1 : q11EdgeS001G038082P08LogP3 = N3.frac (2390626264466526926527059516699153367143639106563850020936582964745929) (37973600054505092859677051882252833667838494866029067232268368297623590601) := rfl
  have hBridge2 : q11EdgeS001G038082P08LogP2 = N3.frac (17878913546856890819680244545582847027787095281) (11297643022911068941105211670741781105688781020401) := rfl
  have hBridge3 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt4 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge8 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge10 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge9.trans hBridge8
  have hInt11 : (11297643022911068941105211670741781105688781020401 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (37973600054505092859677051882252833667838494866029067232268368297623590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17878913546856890819680244545582847027787095281 : Int) * (133712054605622191896409 : Int) * (37973600054505092859677051882252833667838494866029067232268368297623590601 : Int) = (2390626264466526926527059516699153367143639106563850020936582964745929 : Int) * 11297643022911068941105211670741781105688781020401 * 3361196665312975842490201 := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogP2 * (q11EdgeS001G038082P08LogY ^ 2)) = N3.frac (2390626264466526926527059516699153367143639106563850020936582964745929) (37973600054505092859677051882252833667838494866029067232268368297623590601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (37973600054505092859677051882252833667838494866029067232268368297623590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (37973600054505092859677051882252833667838494866029067232268368297623590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2390626264466526926527059516699153367143639106563850020936582964745929 : Int) * 37973600054505092859677051882252833667838494866029067232268368297623590601 = (2390626264466526926527059516699153367143639106563850020936582964745929 : Int) * 37973600054505092859677051882252833667838494866029067232268368297623590601 := rfl
  have hBridge19 : (q11EdgeS001G038082P08LogP2 * (q11EdgeS001G038082P08LogY ^ 2)) = q11EdgeS001G038082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 2 q11EdgeS001G038082P08LogP2 q11EdgeS001G038082P08LogP3 q11EdgeS001G038082P08LogP2_exact hBridge19
theorem q11EdgeS001G038082P08LogP4_exact : (q11EdgeS001G038082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P08LogP4 := by
  have hBridge1 : q11EdgeS001G038082P08LogP4 = N3.frac (319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961) (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801) := rfl
  have hBridge2 : q11EdgeS001G038082P08LogP3 = N3.frac (2390626264466526926527059516699153367143639106563850020936582964745929) (37973600054505092859677051882252833667838494866029067232268368297623590601) := rfl
  have hBridge3 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt4 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge8 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge10 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge9.trans hBridge8
  have hInt11 : (37973600054505092859677051882252833667838494866029067232268368297623590601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2390626264466526926527059516699153367143639106563850020936582964745929 : Int) * (133712054605622191896409 : Int) * (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 : Int) = (319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961 : Int) * 37973600054505092859677051882252833667838494866029067232268368297623590601 * 3361196665312975842490201 := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogP3 * (q11EdgeS001G038082P08LogY ^ 2)) = N3.frac (319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961) (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961 : Int) * 127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 = (319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961 : Int) * 127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 := rfl
  have hBridge19 : (q11EdgeS001G038082P08LogP3 * (q11EdgeS001G038082P08LogY ^ 2)) = q11EdgeS001G038082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 3 q11EdgeS001G038082P08LogP3 q11EdgeS001G038082P08LogP4 q11EdgeS001G038082P08LogP3_exact hBridge19
theorem q11EdgeS001G038082P08LogP5_exact : (q11EdgeS001G038082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P08LogP5 := by
  have hBridge1 : q11EdgeS001G038082P08LogP5 = N3.frac (42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049) (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001) := rfl
  have hBridge2 : q11EdgeS001G038082P08LogP4 = N3.frac (319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961) (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801) := rfl
  have hBridge3 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt4 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge8 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge10 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge9.trans hBridge8
  have hInt11 : (127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (319655549615982847883582597066079837753729342332706766565717230908391235308612678155372468961 : Int) * (133712054605622191896409 : Int) * (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 : Int) = (42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049 : Int) * 127636737873131155814906493815024261396970782686126445141677442442280257077646581940274642778200801 * 3361196665312975842490201 := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogP4 * (q11EdgeS001G038082P08LogY ^ 2)) = N3.frac (42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049) (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049 : Int) * 429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 = (42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049 : Int) * 429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 := rfl
  have hBridge19 : (q11EdgeS001G038082P08LogP4 * (q11EdgeS001G038082P08LogY ^ 2)) = q11EdgeS001G038082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 4 q11EdgeS001G038082P08LogP4 q11EdgeS001G038082P08LogP5 q11EdgeS001G038082P08LogP4_exact hBridge19
theorem q11EdgeS001G038082P08LogP6_exact : (q11EdgeS001G038082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P08LogP6 := by
  have hBridge1 : q11EdgeS001G038082P08LogP6 = N3.frac (5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041) (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201) := rfl
  have hBridge2 : q11EdgeS001G038082P08LogP5 = N3.frac (42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049) (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001) := rfl
  have hBridge3 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hInt4 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge8 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge10 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge9.trans hBridge8
  have hInt11 : (429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42741800305242472429566234461748482887141731898121017142706265887127832688312762540754434126419251179819593079861049 : Int) * (133712054605622191896409 : Int) * (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 : Int) = (5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041 : Int) * 429012177710594849601203233507652996066234424502811684100157592572927031460402961087801481151053749169989850102566252851001 * 3361196665312975842490201 := rfl
  have hBridge15 : (q11EdgeS001G038082P08LogP5 * (q11EdgeS001G038082P08LogY ^ 2)) = N3.frac (5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041) (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041 : Int) * 1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 = (5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041 : Int) * 1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 := rfl
  have hBridge19 : (q11EdgeS001G038082P08LogP5 * (q11EdgeS001G038082P08LogY ^ 2)) = q11EdgeS001G038082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08LogY ^ 2) 5 q11EdgeS001G038082P08LogP5 q11EdgeS001G038082P08LogP6 q11EdgeS001G038082P08LogP5_exact hBridge19
def q11EdgeS001G038082P08LogPositive : QI := ⟨((19847812195 : Rat) / 68719476736), ((317564998743 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P08LogPositive_exact : logPos q11EdgeS001G038082P08LogArgument q11EdgeS001G038082P08LogK = q11EdgeS001G038082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G038082P08LogArgument q11EdgeS001G038082P08LogK q11EdgeS001G038082P08LogDown q11EdgeS001G038082P08LogUp q11EdgeS001G038082P08LogY q11EdgeS001G038082P08LogH0 q11EdgeS001G038082P08LogP6 q11EdgeS001G038082P08LogPositive
    q11EdgeS001G038082P08LogDown_exact q11EdgeS001G038082P08LogUp_exact q11EdgeS001G038082P08LogY_exact q11EdgeS001G038082P08LogH0_exact q11EdgeS001G038082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P08LogDown = N3.frac (733845038373) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P08LogUp = N3.frac (366922519187) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P08LogY = N3.frac (-365666589403) (1833356666149) := rfl
  have hBridge7 : q11EdgeS001G038082P08LogH0 = N3.frac (1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668) (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465) := rfl
  have hBridge8 : q11EdgeS001G038082P08LogP6 = N3.frac (5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041) (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (733845038373 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 733845038372 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G038082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833356666149 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833356666148 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365666589403 : Int) * 1 < (0 : Int) * 1833356666149 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365666589402 rfl
  have hBridge16 : q11EdgeS001G038082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G038082P08LogY) = N3.frac (365666589403) (1833356666149) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365666589403) (1833356666149))
  have hInt18 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365666589403 : Int) * (1506723377161267536218730664682125785148812724070552760871724214813414158276593668471955041227623022597099555755293120941030668 : Int) * (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 : Int) = (-550958398500330723881528017160164162991209897625648751212928822810829285271114031074603890481257164865683393953084475199054282251186811204 : Int) * 1833356666149 * 1486527195767211153868169204104017631369502280902242485407046058265192164010296260169232132188401240874014830605392066128718465 := rfl
  have hBridge22 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0) = N3.frac (-550958398500330723881528017160164162991209897625648751212928822810829285271114031074603890481257164865683393953084475199054282251186811204) (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-550958398500330723881528017160164162991209897625648751212928822810829285271114031074603890481257164865683393953084475199054282251186811204 : Int) * (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 : Int) = (-1101916797000661447763056034320328325982419795251297502425857645621658570542228062149207780962514329731366787906168950398108564502373622408 : Int) * 1 * 2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) = N3.frac (-1101916797000661447763056034320328325982419795251297502425857645621658570542228062149207780962514329731366787906168950398108564502373622408) (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2643689864469653456251282079202288462640906139355434471927405554787453156634466944596872060912499738672879728394418299009377465730345242834371601393207671504949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365666589403 : Int) * (5715093936357180743055220947799069640682431725873357138774937864615085941189739101130302812143396085397940565083438372989434084063522073041 : Int) * (2643689864469653456251282079202288462640906139355434471927405554787453156634466944596872060912499738672879728394418299009377465730345242834371601393207671504949 : Int) = (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523 : Int) * 1833356666149 * 1441994301099509191403270142353850754444625002903382328823300325454938732658842648477164620781651119366215952444057670388513956968620018231655541201 := rfl
  have hBridge32 : ((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) = N3.frac (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523) (2643689864469653456251282079202288462640906139355434471927405554787453156634466944596872060912499738672879728394418299009377465730345242834371601393207671504949) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833356666149 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365666589403 : Int) * (-365666589403 : Int) * (3361196665312975842490201 : Int) = (133712054605622191896409 : Int) * 1833356666149 * 1833356666149 := rfl
  have hBridge37 : (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) = N3.frac (133712054605622191896409) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G038082P08LogY ^ 2) = (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogY) := pow_two q11EdgeS001G038082P08LogY
  have hBridge39 : (q11EdgeS001G038082P08LogY ^ 2) = N3.frac (133712054605622191896409) (3361196665312975842490201) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3361196665312975842490201 - (133712054605622191896409 : Int) * 1) * (3361196665312975842490201 : Int) = (3227484610707353650593792 : Int) * 1 * 3361196665312975842490201 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2)) = N3.frac (3227484610707353650593792) (3361196665312975842490201) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2643689864469653456251282079202288462640906139355434471927405554787453156634466944596872060912499738672879728394418299009377465730345242834371601393207671504949 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3361196665312975842490201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2538521009827409270925516806415992816404159446587404499910760297576363471145676594221480562467496100631298180944940753983556880544457869461007668648200275755008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3227484610707353650593792 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523 : Int) * 3361196665312975842490201 * (2538521009827409270925516806415992816404159446587404499910760297576363471145676594221480562467496100631298180944940753983556880544457869461007668648200275755008 : Int) = (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523 : Int) * 2643689864469653456251282079202288462640906139355434471927405554787453156634466944596872060912499738672879728394418299009377465730345242834371601393207671504949 * (3227484610707353650593792 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))) = N3.frac (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523) (2538521009827409270925516806415992816404159446587404499910760297576363471145676594221480562467496100631298180944940753983556880544457869461007668648200275755008) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2538521009827409270925516806415992816404159446587404499910760297576363471145676594221480562467496100631298180944940753983556880544457869461007668648200275755008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523 : Int) * (1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 : Int) = (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523 : Int) * 1 * 2538521009827409270925516806415992816404159446587404499910760297576363471145676594221480562467496100631298180944940753983556880544457869461007668648200275755008 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2)))) = N3.frac (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523) (1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G038082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G038082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G038082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G038082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((366922519187 : Int) * 1099511627776 - (733845038373 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G038082P08LogUp - q11EdgeS001G038082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (733845038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (733845038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (733845038373 : Int) = (1 : Int) * 1099511627776 * (733845038373 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G038082P08LogUp - q11EdgeS001G038082P08LogDown) / q11EdgeS001G038082P08LogDown) = N3.frac (1) (733845038373) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (162888431463925428217720661745026205719266897822691788744273785761149989398514248129211669424997666457174966610633698380611566501602713290414658738259517694279680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-1101916797000661447763056034320328325982419795251297502425857645621658570542228062149207780962514329731366787906168950398108564502373622408 : Int) * 1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 - (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523 : Int) * 2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285) * (162888431463925428217720661745026205719266897822691788744273785761149989398514248129211669424997666457174966610633698380611566501602713290414658738259517694279680 : Int) = (-65859620723741090420653841075890990475023357042976766811778944360623272241121938441922906013057910187322605224603942493143587797915364507120058645190728420511769 : Int) * 2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 * 1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) = N3.frac (-65859620723741090420653841075890990475023357042976766811778944360623272241121938441922906013057910187322605224603942493143587797915364507120058645190728420511769) (162888431463925428217720661745026205719266897822691788744273785761149989398514248129211669424997666457174966610633698380611566501602713290414658738259517694279680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G038082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (162888431463925428217720661745026205719266897822691788744273785761149989398514248129211669424997666457174966610633698380611566501602713290414658738259517694279680 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (15534251352684538671276155638220425197531404287594965814998034072985648097850251019402663176059500356404778157294626081524998331222792939225641130281402368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-65859620723741090420653841075890990475023357042976766811778944360623272241121938441922906013057910187322605224603942493143587797915364507120058645190728420511769 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 162888431463925428217720661745026205719266897822691788744273785761149989398514248129211669424997666457174966610633698380611566501602713290414658738259517694279680) * (15534251352684538671276155638220425197531404287594965814998034072985648097850251019402663176059500356404778157294626081524998331222792939225641130281402368000000000000000000000 : Int) = (4486659649973936561133306867331850226276307942621096106071762908924062664268227435127045503689383073474526449872661820492345447562371933832968388529223312841938188044645483831 : Int) * 162888431463925428217720661745026205719266897822691788744273785761149989398514248129211669424997666457174966610633698380611566501602713290414658738259517694279680 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) + ((q11EdgeS001G038082P08LogK : Rat) * L2.lo)) = N3.frac (4486659649973936561133306867331850226276307942621096106071762908924062664268227435127045503689383073474526449872661820492345447562371933832968388529223312841938188044645483831) (15534251352684538671276155638220425197531404287594965814998034072985648097850251019402663176059500356404778157294626081524998331222792939225641130281402368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-1101916797000661447763056034320328325982419795251297502425857645621658570542228062149207780962514329731366787906168950398108564502373622408 : Int) * 1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 + (2089818907825496224321431922074286894844825506620513536441594094567042233496586133209708731609095458717206256474163457971381758874589311652710722584523 : Int) * 2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285) * (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 : Int) = (-197578860562062712236329430500170391427869162098414660337541410021842363906743295533397395467698007222964312461563009994324900755782139187926405962984928871452597 : Int) * 2725334543771596105343074157486372493264306342868386594823849744615164312340755573653666160414214170535118540763484569740802229698216741285 * 1269260504913704635462758403207996408202079723293702249955380148788181735572838297110740281233748050315649090472470376991778440272228934730503834324100137877504 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) = N3.frac (-197578860562062712236329430500170391427869162098414660337541410021842363906743295533397395467698007222964312461563009994324900755782139187926405962984928871452597) (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (733845038373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-197578860562062712236329430500170391427869162098414660337541410021842363906743295533397395467698007222964312461563009994324900755782139187926405962984928871452597 : Int) * 733845038373 + (1 : Int) * 488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040) * (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 : Int) = (-197578860561396815120672437176583861330574557388057658323575467507663335282590259710340620390903854525251619004440131362385350371538235087042055621106101179912117 : Int) * 488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 * 733845038373 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) + ((q11EdgeS001G038082P08LogUp - q11EdgeS001G038082P08LogDown) / q11EdgeS001G038082P08LogDown)) = N3.frac (-197578860561396815120672437176583861330574557388057658323575467507663335282590259710340620390903854525251619004440131362385350371538235087042055621106101179912117) (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G038082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46602754058053616013828466914661275592594212862784897444994102218956944293550753058207989528178501069214334471883878244574994993668378817676923390844207104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-197578860561396815120672437176583861330574557388057658323575467507663335282590259710340620390903854525251619004440131362385350371538235087042055621106101179912117 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040) * (46602754058053616013828466914661275592594212862784897444994102218956944293550753058207989528178501069214334471883878244574994993668378817676923390844207104000000000000000000000 : Int) = (13459979103446824192770509986597228228109917835556361660435515612346009709781646967237935409427964701714762027616212496657789852403126803987990841205926719292724542639526752347 : Int) * 488665294391776284653161985235078617157800693468075366232821357283449968195542744387635008274992999371524899831901095141834699504808139871243976214778553082839040 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) + ((q11EdgeS001G038082P08LogUp - q11EdgeS001G038082P08LogDown) / q11EdgeS001G038082P08LogDown)) + ((q11EdgeS001G038082P08LogK : Rat) * L2.hi)) = N3.frac (13459979103446824192770509986597228228109917835556361660435515612346009709781646967237935409427964701714762027616212496657789852403126803987990841205926719292724542639526752347) (46602754058053616013828466914661275592594212862784897444994102218956944293550753058207989528178501069214334471883878244574994993668378817676923390844207104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (15534251352684538671276155638220425197531404287594965814998034072985648097850251019402663176059500356404778157294626081524998331222792939225641130281402368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317564995120 : Int) * 15534251352684538671276155638220425197531404287594965814998034072985648097850251019402663176059500356404778157294626081524998331222792939225641130281402368000000000000000000000 ≤ (4486659649973936561133306867331850226276307942621096106071762908924062664268227435127045503689383073474526449872661820492345447562371933832968388529223312841938188044645483831 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11622462262978319605932106924511834497916592007881679863755914740733891607337486302796465093876748704306342189795439584632432878262857649033104027170297575744138487869898489856 rfl
  have hInt115 : (4486659649973936561133306867331850226276307942621096106071762908924062664268227435127045503689383073474526449872661820492345447562371933832968388529223312841938188044645483831 : Int) * 1099511627776 < ((317564995120 : Int)+1) * 15534251352684538671276155638220425197531404287594965814998034072985648097850251019402663176059500356404778157294626081524998331222792939225641130281402368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3911789089706219065344048713708590699614812279713285951242119332251756490512764716606198082182751652098435967499186496892565452959935290192537103111104792255861512130101510143 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) + ((q11EdgeS001G038082P08LogK : Rat) * L2.lo))) = N3.frac (317564995120) 1099511627776 := root129_rdn_cert (317564995120 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46602754058053616013828466914661275592594212862784897444994102218956944293550753058207989528178501069214334471883878244574994993668378817676923390844207104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317564998743 : Int)-1) * 46602754058053616013828466914661275592594212862784897444994102218956944293550753058207989528178501069214334471883878244574994993668378817676923390844207104000000000000000000000 < (13459979103446824192770509986597228228109917835556361660435515612346009709781646967237935409427964701714762027616212496657789852403126803987990841205926719292724542639526752347 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 42230796050812496214985747460615486935423724121460862651941115006711032834983257427335620600572513940605038099580026757341720404220674194237018648367522143571179071348798390271 rfl
  have hInt119 : (13459979103446824192770509986597228228109917835556361660435515612346009709781646967237935409427964701714762027616212496657789852403126803987990841205926719292724542639526752347 : Int) * 1099511627776 ≤ (317564998743 : Int) * 46602754058053616013828466914661275592594212862784897444994102218956944293550753058207989528178501069214334471883878244574994993668378817676923390844207104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4371958007241119798842719454045788657170488741324034793052987212245911458567495630872368927605987128609296372303851487233274589447704623439904742476684960428820928651201609728 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) + ((q11EdgeS001G038082P08LogUp - q11EdgeS001G038082P08LogDown) / q11EdgeS001G038082P08LogDown)) + ((q11EdgeS001G038082P08LogK : Rat) * L2.hi))) = N3.frac (317564998743) 1099511627776 := root129_rup_cert (317564998743 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G038082P08LogPositive.lo = N3.frac (19847812195) (68719476736) := rfl
  have hBridge122 : q11EdgeS001G038082P08LogPositive.hi = N3.frac (317564998743) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317564995120 : Int) * 68719476736 = (19847812195 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) + ((q11EdgeS001G038082P08LogK : Rat) * L2.lo))) = q11EdgeS001G038082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317564998743 : Int) * 1099511627776 = (317564998743 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G038082P08LogY * q11EdgeS001G038082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G038082P08LogY) * q11EdgeS001G038082P08LogP6) / ((1 : Rat) - (q11EdgeS001G038082P08LogY ^ 2))))) + ((q11EdgeS001G038082P08LogUp - q11EdgeS001G038082P08LogDown) / q11EdgeS001G038082P08LogDown)) + ((q11EdgeS001G038082P08LogK : Rat) * L2.hi))) = q11EdgeS001G038082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G038082P08LogValue : QI := ⟨((19847812195 : Rat) / 68719476736), ((317564998743 : Rat) / 1099511627776)⟩
theorem q11EdgeS001G038082P08LogValue_exact : logI q11EdgeS001G038082P08LogArgument = q11EdgeS001G038082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G038082P08LogArgument q11EdgeS001G038082P08LogK q11EdgeS001G038082P08LogPositive q11EdgeS001G038082P08LogValue q11EdgeS001G038082P08LogK_exact q11EdgeS001G038082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P08LogArgument = N3.frac (2100899015211223546436262970613681429500481) (1573876482921484851173882678244162025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1573876482921484851173882678244162025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1573876482921484851173882678244162024999999 rfl
  have hInt7 : (0 : Int) * 1573876482921484851173882678244162025000000 < (2100899015211223546436262970613681429500481 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2100899015211223546436262970613681429500480 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G038082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P08LogPositive.lo = N3.frac (19847812195) (68719476736) := rfl
  have hBridge10 : q11EdgeS001G038082P08LogPositive.hi = N3.frac (317564998743) (1099511627776) := rfl
  have hBridge11 : q11EdgeS001G038082P08LogValue.lo = N3.frac (19847812195) (68719476736) := rfl
  have hBridge12 : q11EdgeS001G038082P08LogValue.hi = N3.frac (317564998743) (1099511627776) := rfl
  have hInt13 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (19847812195 : Int) * 68719476736 = (19847812195 : Int) * 68719476736 := rfl
  have hBridge16 : q11EdgeS001G038082P08LogPositive.lo = q11EdgeS001G038082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317564998743 : Int) * 1099511627776 = (317564998743 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS001G038082P08LogPositive.hi = q11EdgeS001G038082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G038082P08AtanMagnitude : Rat := ((205591402213371550313 : Rat) / 24650871025000000000)
def q11EdgeS001G038082P08AtanReduced : Rat := ((24650871025000000000 : Rat) / 205591402213371550313)
def q11EdgeS001G038082P08AtanRatio : Rat := ((24650871025000000000 : Rat) / 205591402213371550313)
def q11EdgeS001G038082P08AtanDown : Rat := ((131833914429 : Rat) / 1099511627776)
def q11EdgeS001G038082P08AtanUp : Rat := ((65916957215 : Rat) / 549755813888)
def q11EdgeS001G038082P08AtanIndex : Nat := 0
theorem q11EdgeS001G038082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G038082P08AtanArgument = q11EdgeS001G038082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G038082P08AtanArgument = N3.frac (205591402213371550313) (24650871025000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt5 : (0 : Int) * 24650871025000000000 ≤ (205591402213371550313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205591402213371550313 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G038082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G038082P08AtanMagnitude = N3.frac (205591402213371550313) (24650871025000000000) := rfl
  have hInt8 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (205591402213371550313 : Int) * 24650871025000000000 = (205591402213371550313 : Int) * 24650871025000000000 := rfl
  have hBridge11 : q11EdgeS001G038082P08AtanArgument = q11EdgeS001G038082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G038082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G038082P08AtanMagnitude = q11EdgeS001G038082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G038082P08AtanMagnitude = N3.frac (205591402213371550313) (24650871025000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt5 : (1 : Int) * 24650871025000000000 < (205591402213371550313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180940531188371550312 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24650871025000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24650871025000000000 * (205591402213371550313 : Int) = (24650871025000000000 : Int) * 1 * (205591402213371550313 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G038082P08AtanMagnitude) = N3.frac (24650871025000000000) (205591402213371550313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G038082P08AtanReduced = N3.frac (24650871025000000000) (205591402213371550313) := rfl
  have hInt14 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24650871025000000000 : Int) * 205591402213371550313 = (24650871025000000000 : Int) * 205591402213371550313 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G038082P08AtanMagnitude) = q11EdgeS001G038082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G038082P08AtanIndex_exact : atIdx q11EdgeS001G038082P08AtanReduced = q11EdgeS001G038082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G038082P08AtanReduced = N3.frac (24650871025000000000) (205591402213371550313) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (205591402213371550313 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205591402213371550312 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24650871025000000000 : Int) * 8 < (1 : Int) * 205591402213371550313 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 8384434013371550312 rfl
  have hBridge13 : q11EdgeS001G038082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G038082P08AtanIndex]
theorem q11EdgeS001G038082P08AtanRatio_exact : (q11EdgeS001G038082P08AtanReduced - (q11EdgeS001G038082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G038082P08AtanReduced * ((q11EdgeS001G038082P08AtanIndex : Rat) / 4)) = q11EdgeS001G038082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G038082P08AtanReduced = N3.frac (24650871025000000000) (205591402213371550313) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G038082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G038082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G038082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24650871025000000000 : Int) * 1 - (0 : Int) * 205591402213371550313) * (205591402213371550313 : Int) = (24650871025000000000 : Int) * 205591402213371550313 * 1 := rfl
  have hBridge16 : (q11EdgeS001G038082P08AtanReduced - ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (24650871025000000000) (205591402213371550313) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24650871025000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 205591402213371550313 * 1 := rfl
  have hBridge22 : (q11EdgeS001G038082P08AtanReduced * ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G038082P08AtanReduced * ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24650871025000000000 : Int) * 1 * (205591402213371550313 : Int) = (24650871025000000000 : Int) * 205591402213371550313 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P08AtanReduced - ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P08AtanReduced * ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24650871025000000000) (205591402213371550313) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G038082P08AtanRatio = N3.frac (24650871025000000000) (205591402213371550313) := rfl
  have hInt35 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (205591402213371550313 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24650871025000000000 : Int) * 205591402213371550313 = (24650871025000000000 : Int) * 205591402213371550313 := rfl
  have hBridge38 : ((q11EdgeS001G038082P08AtanReduced - ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G038082P08AtanReduced * ((q11EdgeS001G038082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G038082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G038082P08AtanDown_exact : rdn q11EdgeS001G038082P08AtanRatio = q11EdgeS001G038082P08AtanDown := by
  have hBridge1 : q11EdgeS001G038082P08AtanRatio = N3.frac (24650871025000000000) (205591402213371550313) := rfl
  have hInt2 : 0 < (205591402213371550313 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (131833914429 : Int) * 205591402213371550313 ≤ (24650871025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 58237426852889833723 rfl
  have hInt4 : (24650871025000000000 : Int) * 1099511627776 < ((131833914429 : Int)+1) * 205591402213371550313 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 147353975360481716589 rfl
  have hBridge5 : (rdn q11EdgeS001G038082P08AtanRatio) = N3.frac (131833914429) 1099511627776 := root129_rdn_cert (131833914429 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131833914429 : Int) * 1099511627776 = (131833914429 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G038082P08AtanRatio) = q11EdgeS001G038082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G038082P08AtanUp_exact : rup q11EdgeS001G038082P08AtanRatio = q11EdgeS001G038082P08AtanUp := by
  have hBridge1 : q11EdgeS001G038082P08AtanRatio = N3.frac (24650871025000000000) (205591402213371550313) := rfl
  have hInt2 : 0 < (205591402213371550313 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((131833914430 : Int)-1) * 205591402213371550313 < (24650871025000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 58237426852889833722 rfl
  have hInt4 : (24650871025000000000 : Int) * 1099511627776 ≤ (131833914430 : Int) * 205591402213371550313 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 147353975360481716590 rfl
  have hBridge5 : (rup q11EdgeS001G038082P08AtanRatio) = N3.frac (131833914430) 1099511627776 := root129_rup_cert (131833914430 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G038082P08AtanUp = N3.frac (65916957215) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (131833914430 : Int) * 549755813888 = (65916957215 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G038082P08AtanRatio) = q11EdgeS001G038082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G038082P08AtanH0 : Rat := ((141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411 : Rat) / (55 * 2 ^ 400))
def q11EdgeS001G038082P08AtanH1 : Rat := ((116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727 : Rat) / (165 * 2 ^ 320))
def q11EdgeS001G038082P08AtanH2 : Rat := ((19237942558101404408906500214907862381743365091836004802758276814067206211 : Rat) / (55 * 2 ^ 240))
def q11EdgeS001G038082P08AtanH3 : Rat := ((15898868737083136510298049978876583416320047289655 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G038082P08AtanH4 : Rat := ((13141762386817864872203567 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G038082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G038082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G038082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G038082P08AtanP1 : Rat := ((17380180993672894396041 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G038082P08AtanP2 : Rat := ((302070691372828518834188792165649382156473681 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G038082P08AtanP3 : Rat := ((5250043288943664975123317319509838759984613135853690392734807096921 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G038082P08AtanP4 : Rat := ((91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G038082P08AtanP5 : Rat := ((1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G038082P08AtanP6 : Rat := ((27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G038082P08AtanH6_exact : hsum (-q11EdgeS001G038082P08AtanDown ^ 2) 6 0 = q11EdgeS001G038082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge8 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (-17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G038082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G038082P08AtanH5_exact : hsum (-q11EdgeS001G038082P08AtanDown ^ 2) 5 1 = q11EdgeS001G038082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge8 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (-17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17380180993672894396041 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH6)) = q11EdgeS001G038082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P08AtanDown ^ 2) 5 0 q11EdgeS001G038082P08AtanH6 q11EdgeS001G038082P08AtanH5 q11EdgeS001G038082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dfe5e0c5d103930e : q11EdgeS001G038082P08AtanH4 = N3.frac (13141762386817864872203567) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanH4_exact : hsum (-q11EdgeS001G038082P08AtanDown ^ 2) 4 2 = q11EdgeS001G038082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge8 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (-17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P08AtanH4 = N3.frac (13141762386817864872203567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfe5e0c5d103930e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17380180993672894396041 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17380180993672894396041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH5) = N3.frac (-17380180993672894396041) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17380180993672894396041 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13141762386817864872203567 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH5)) = N3.frac (13141762386817864872203567) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13141762386817864872203567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13141762386817864872203567 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH5)) = q11EdgeS001G038082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P08AtanDown ^ 2) 4 1 q11EdgeS001G038082P08AtanH5 q11EdgeS001G038082P08AtanH4 q11EdgeS001G038082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_983edeb39dd6fc3b : q11EdgeS001G038082P08AtanH3 = N3.frac (15898868737083136510298049978876583416320047289655) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanH3_exact : hsum (-q11EdgeS001G038082P08AtanDown ^ 2) 3 3 = q11EdgeS001G038082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge8 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (-17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P08AtanH3 = N3.frac (15898868737083136510298049978876583416320047289655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_983edeb39dd6fc3b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P08AtanH4 = N3.frac (13141762386817864872203567) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dfe5e0c5d103930e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17380180993672894396041 : Int) * (13141762386817864872203567 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-25378467650970798563211883000361399985030097583 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH4) = N3.frac (-25378467650970798563211883000361399985030097583) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-25378467650970798563211883000361399985030097583 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15898868737083136510298049978876583416320047289655 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH4)) = N3.frac (15898868737083136510298049978876583416320047289655) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15898868737083136510298049978876583416320047289655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15898868737083136510298049978876583416320047289655 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH4)) = q11EdgeS001G038082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P08AtanDown ^ 2) 3 2 q11EdgeS001G038082P08AtanH4 q11EdgeS001G038082P08AtanH3 q11EdgeS001G038082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_2a72d4087c0c3d1a : q11EdgeS001G038082P08AtanH2 = N3.frac (19237942558101404408906500214907862381743365091836004802758276814067206211) (((55 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanH2_exact : hsum (-q11EdgeS001G038082P08AtanDown ^ 2) 2 4 = q11EdgeS001G038082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge8 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (-17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P08AtanH2 = N3.frac (19237942558101404408906500214907862381743365091836004802758276814067206211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a72d4087c0c3d1a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P08AtanH3 = N3.frac (15898868737083136510298049978876583416320047289655) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_983edeb39dd6fc3b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17380180993672894396041 : Int) * (15898868737083136510298049978876583416320047289655 : Int) * (((11 * 2 ^ 240 : Nat) : Int) : Int) = (-39475030892164643301954458652848258471791554759160747315878280030322265 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH3) = N3.frac (-39475030892164643301954458652848258471791554759160747315878280030322265) (((11 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 240 : Nat) : Int) + (-39475030892164643301954458652848258471791554759160747315878280030322265 : Int) * 5) * (((55 * 2 ^ 240 : Nat) : Int) : Int) = (19237942558101404408906500214907862381743365091836004802758276814067206211 : Int) * 5 * ((11 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH3)) = N3.frac (19237942558101404408906500214907862381743365091836004802758276814067206211) (((55 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (19237942558101404408906500214907862381743365091836004802758276814067206211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) = (19237942558101404408906500214907862381743365091836004802758276814067206211 : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH3)) = q11EdgeS001G038082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P08AtanDown ^ 2) 2 3 q11EdgeS001G038082P08AtanH3 q11EdgeS001G038082P08AtanH2 q11EdgeS001G038082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_4cbe36b40c0b21f9 : q11EdgeS001G038082P08AtanH1 = N3.frac (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727) (((165 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanH1_exact : hsum (-q11EdgeS001G038082P08AtanDown ^ 2) 1 5 = q11EdgeS001G038082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge8 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (-17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P08AtanH1 = N3.frac (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cbe36b40c0b21f9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P08AtanH2 = N3.frac (19237942558101404408906500214907862381743365091836004802758276814067206211) (((55 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_2a72d4087c0c3d1a
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((55 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt22 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17380180993672894396041 : Int) * (19237942558101404408906500214907862381743365091836004802758276814067206211 : Int) * (((55 * 2 ^ 320 : Nat) : Int) : Int) = (-334358923605684930812988250020657079076785206934813375584086067608853858420749393899135049010651 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((55 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH2) = N3.frac (-334358923605684930812988250020657079076785206934813375584086067608853858420749393899135049010651) (((55 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 320 : Nat) : Int) + (-334358923605684930812988250020657079076785206934813375584086067608853858420749393899135049010651 : Int) * 3) * (((165 * 2 ^ 320 : Nat) : Int) : Int) = (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727 : Int) * 3 * ((55 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH2)) = N3.frac (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727) (((165 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt31 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt32 : (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) = (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727 : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH2)) = q11EdgeS001G038082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P08AtanDown ^ 2) 1 4 q11EdgeS001G038082P08AtanH2 q11EdgeS001G038082P08AtanH1 q11EdgeS001G038082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_14e9f58a0c285298 : q11EdgeS001G038082P08AtanH0 = N3.frac (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411) (((55 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanH0_exact : hsum (-q11EdgeS001G038082P08AtanDown ^ 2) 0 6 = q11EdgeS001G038082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge8 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (-17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G038082P08AtanH0 = N3.frac (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14e9f58a0c285298
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G038082P08AtanH1 = N3.frac (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727) (((165 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_4cbe36b40c0b21f9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((165 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 165 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 164)
  have hInt22 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt23 : (-17380180993672894396041 : Int) * (116476210204832999739287229089263395065918393108811462220335030227395523342672982069565509634479727 : Int) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (-674792538272362442642286505547895449924389712233105831005450458572116857242383859450729109356603878167335504522974520269 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((165 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH1) = N3.frac (-674792538272362442642286505547895449924389712233105831005450458572116857242383859450729109356603878167335504522974520269) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt27 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt28 : ((1 : Int) * ((55 * 2 ^ 400 : Nat) : Int) + (-674792538272362442642286505547895449924389712233105831005450458572116857242383859450729109356603878167335504522974520269 : Int) * 1) * (((55 * 2 ^ 400 : Nat) : Int) : Int) = (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411 : Int) * 1 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH1)) = N3.frac (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411) (((55 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt31 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt32 : (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) = (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411 : Int) * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G038082P08AtanDown ^ 2)) * q11EdgeS001G038082P08AtanH1)) = q11EdgeS001G038082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G038082P08AtanDown ^ 2) 0 5 q11EdgeS001G038082P08AtanH1 q11EdgeS001G038082P08AtanH0 q11EdgeS001G038082P08AtanH1_exact hBridge33
theorem q11EdgeS001G038082P08AtanP0_exact : (q11EdgeS001G038082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G038082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G038082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3ee19d1e863aacd3 : q11EdgeS001G038082P08AtanP1 = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanP1_exact : (q11EdgeS001G038082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G038082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G038082P08AtanP1 = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ee19d1e863aacd3
  have hBridge2 : q11EdgeS001G038082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge10 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17380180993672894396041 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08AtanP0 * (q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17380180993672894396041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17380180993672894396041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P08AtanP0 * (q11EdgeS001G038082P08AtanDown ^ 2)) = q11EdgeS001G038082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08AtanDown ^ 2) 0 q11EdgeS001G038082P08AtanP0 q11EdgeS001G038082P08AtanP1 q11EdgeS001G038082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_c9935f1f3d8bcb46 : q11EdgeS001G038082P08AtanP2 = N3.frac (302070691372828518834188792165649382156473681) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanP2_exact : (q11EdgeS001G038082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G038082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G038082P08AtanP2 = N3.frac (302070691372828518834188792165649382156473681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c9935f1f3d8bcb46
  have hBridge2 : q11EdgeS001G038082P08AtanP1 = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3ee19d1e863aacd3
  have hBridge3 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge10 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17380180993672894396041 : Int) * (17380180993672894396041 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (302070691372828518834188792165649382156473681 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08AtanP1 * (q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (302070691372828518834188792165649382156473681) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (302070691372828518834188792165649382156473681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (302070691372828518834188792165649382156473681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P08AtanP1 * (q11EdgeS001G038082P08AtanDown ^ 2)) = q11EdgeS001G038082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08AtanDown ^ 2) 1 q11EdgeS001G038082P08AtanP1 q11EdgeS001G038082P08AtanP2 q11EdgeS001G038082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_04ebc7e9cdb5e5a2 : q11EdgeS001G038082P08AtanP3 = N3.frac (5250043288943664975123317319509838759984613135853690392734807096921) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanP3_exact : (q11EdgeS001G038082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G038082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G038082P08AtanP3 = N3.frac (5250043288943664975123317319509838759984613135853690392734807096921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04ebc7e9cdb5e5a2
  have hBridge2 : q11EdgeS001G038082P08AtanP2 = N3.frac (302070691372828518834188792165649382156473681) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c9935f1f3d8bcb46
  have hBridge3 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge10 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (302070691372828518834188792165649382156473681 : Int) * (17380180993672894396041 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5250043288943664975123317319509838759984613135853690392734807096921 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08AtanP2 * (q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (5250043288943664975123317319509838759984613135853690392734807096921) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5250043288943664975123317319509838759984613135853690392734807096921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5250043288943664975123317319509838759984613135853690392734807096921 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P08AtanP2 * (q11EdgeS001G038082P08AtanDown ^ 2)) = q11EdgeS001G038082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08AtanDown ^ 2) 2 q11EdgeS001G038082P08AtanP2 q11EdgeS001G038082P08AtanP3 q11EdgeS001G038082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c36583c09d31f5a4 : q11EdgeS001G038082P08AtanP4 = N3.frac (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanP4_exact : (q11EdgeS001G038082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G038082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G038082P08AtanP4 = N3.frac (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c36583c09d31f5a4
  have hBridge2 : q11EdgeS001G038082P08AtanP3 = N3.frac (5250043288943664975123317319509838759984613135853690392734807096921) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_04ebc7e9cdb5e5a2
  have hBridge3 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge10 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5250043288943664975123317319509838759984613135853690392734807096921 : Int) * (17380180993672894396041 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08AtanP3 * (q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P08AtanP3 * (q11EdgeS001G038082P08AtanDown ^ 2)) = q11EdgeS001G038082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08AtanDown ^ 2) 3 q11EdgeS001G038082P08AtanP3 q11EdgeS001G038082P08AtanP4 q11EdgeS001G038082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_371bb98f5d7a6502 : q11EdgeS001G038082P08AtanP5 = N3.frac (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanP5_exact : (q11EdgeS001G038082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G038082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G038082P08AtanP5 = N3.frac (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_371bb98f5d7a6502
  have hBridge2 : q11EdgeS001G038082P08AtanP4 = N3.frac (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c36583c09d31f5a4
  have hBridge3 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge10 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (91246702586458617756500950203961257589987230174779575207219503675188165138314296845689761 : Int) * (17380180993672894396041 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08AtanP4 * (q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P08AtanP4 * (q11EdgeS001G038082P08AtanDown ^ 2)) = q11EdgeS001G038082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08AtanDown ^ 2) 4 q11EdgeS001G038082P08AtanP4 q11EdgeS001G038082P08AtanP5 q11EdgeS001G038082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_e2a6275a25de5e10 : q11EdgeS001G038082P08AtanP6 = N3.frac (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanP6_exact : (q11EdgeS001G038082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G038082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G038082P08AtanP6 = N3.frac (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2a6275a25de5e10
  have hBridge2 : q11EdgeS001G038082P08AtanP5 = N3.frac (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_371bb98f5d7a6502
  have hBridge3 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (131833914429 : Int) * (131833914429 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17380180993672894396041 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G038082P08AtanDown ^ 2) = (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanDown) := pow_two q11EdgeS001G038082P08AtanDown
  have hBridge10 : (q11EdgeS001G038082P08AtanDown ^ 2) = N3.frac (17380180993672894396041) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1585884206028491402340237941101627307762810171188197325438491207283763498783906878315394008111728676102152636201 : Int) * (17380180993672894396041 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G038082P08AtanP5 * (q11EdgeS001G038082P08AtanDown ^ 2)) = N3.frac (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G038082P08AtanP5 * (q11EdgeS001G038082P08AtanDown ^ 2)) = q11EdgeS001G038082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G038082P08AtanDown ^ 2) 5 q11EdgeS001G038082P08AtanP5 q11EdgeS001G038082P08AtanP6 q11EdgeS001G038082P08AtanP5_exact hBridge19
def q11EdgeS001G038082P08AtanSeries : QI := ⟨((292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Rat) / (715 * 2 ^ 520)), ((292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G038082P08AtanShifted : QI := ⟨((292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Rat) / (715 * 2 ^ 520)), ((292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Rat) / (715 * 2 ^ 520))⟩
def q11EdgeS001G038082P08AtanPositive : QI := ⟨((67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489 : Rat) / (13637542724609375 * 2 ^ 520)), ((67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623 : Rat) / (13637542724609375 * 2 ^ 520))⟩
def q11EdgeS001G038082P08AtanValue : QI := ⟨((797950644851 : Rat) / 549755813888), ((199487661213 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_21829ae8063c7d3e : q11EdgeS001G038082P08AtanSeries.lo = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c9714218a49503b7 : q11EdgeS001G038082P08AtanSeries.hi = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanSeries_exact : atser q11EdgeS001G038082P08AtanRatio = q11EdgeS001G038082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G038082P08AtanRatio q11EdgeS001G038082P08AtanDown q11EdgeS001G038082P08AtanUp q11EdgeS001G038082P08AtanH0 q11EdgeS001G038082P08AtanP6 q11EdgeS001G038082P08AtanSeries
    q11EdgeS001G038082P08AtanDown_exact q11EdgeS001G038082P08AtanUp_exact q11EdgeS001G038082P08AtanH0_exact q11EdgeS001G038082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P08AtanDown = N3.frac (131833914429) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G038082P08AtanUp = N3.frac (65916957215) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G038082P08AtanH0 = N3.frac (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411) (((55 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_14e9f58a0c285298
  have hBridge7 : q11EdgeS001G038082P08AtanP6 = N3.frac (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_e2a6275a25de5e10
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (131833914429 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 131833914429 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G038082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((55 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt14 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt15 : (131833914429 : Int) * (141348950756507609988433267954617757638209428893374187374680814151163502353683881845179765321050976850807338953978137615411 : Int) * (((55 * 2 ^ 440 : Nat) : Int) : Int) = (18634585478662359070102417127305905315879562989510052783431082613992541440083500972093975807457736194496194623223952163526879885665319 : Int) * 1099511627776 * ((55 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanH0) = N3.frac (18634585478662359070102417127305905315879562989510052783431082613992541440083500972093975807457736194496194623223952163526879885665319) (((55 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (131833914429 : Int) * (27562954535782414882424221716448051959118767527011512362542114130079354585490733920398852855943977287364978496439682435749467887680241 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3633732189680756302172490941843135983802209404403979666901252699133633407403134180634270064960280565720394117991054175394529639986720275308097389 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanP6) = N3.frac (3633732189680756302172490941843135983802209404403979666901252699133633407403134180634270064960280565720394117991054175394529639986720275308097389) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (3633732189680756302172490941843135983802209404403979666901252699133633407403134180634270064960280565720394117991054175394529639986720275308097389 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3633732189680756302172490941843135983802209404403979666901252699133633407403134180634270064960280565720394117991054175394529639986720275308097389 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanP6) / (13 : Rat)) = N3.frac (3633732189680756302172490941843135983802209404403979666901252699133633407403134180634270064960280565720394117991054175394529639986720275308097389) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : ((18634585478662359070102417127305905315879562989510052783431082613992541440083500972093975807457736194496194623223952163526879885665319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3633732189680756302172490941843135983802209404403979666901252699133633407403134180634270064960280565720394117991054175394529639986720275308097389 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanH0) - ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanP6) / (13 : Rat))) = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((55 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 55 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 54)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt37 : ((18634585478662359070102417127305905315879562989510052783431082613992541440083500972093975807457736194496194623223952163526879885665319 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3633732189680756302172490941843135983802209404403979666901252699133633407403134180634270064960280565720394117991054175394529639986720275308097389 : Int) * ((55 * 2 ^ 440 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (292861809798819726911920987506890680589397016890908316515407993059527968118560287956870413691379684516178304995776846852599733209390014647233478653371223388267 : Int) * ((55 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanH0) + ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanP6) / (13 : Rat))) = N3.frac (292861809798819726911920987506890680589397016890908316515407993059527968118560287956870413691379684516178304995776846852599733209390014647233478653371223388267) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((65916957215 : Int) * 1099511627776 - (131833914429 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G038082P08AtanUp - q11EdgeS001G038082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt47 : ((292861809798819726911920987506890680589397016890908316515407993059527968118560287956870413691379684516178304995776846852599733209390014647233478653371223388267 : Int) * 1099511627776 + (1 : Int) * ((715 * 2 ^ 520 : Nat) : Int)) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * ((715 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanH0) + ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P08AtanUp - q11EdgeS001G038082P08AtanDown)) = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G038082P08AtanSeries.lo = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21829ae8063c7d3e
  have hBridge52 : q11EdgeS001G038082P08AtanSeries.hi = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9714218a49503b7
  have hInt53 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt54 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt55 : (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanH0) - ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanP6) / (13 : Rat))) = q11EdgeS001G038082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt58 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt59 : (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanH0) + ((q11EdgeS001G038082P08AtanDown * q11EdgeS001G038082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G038082P08AtanUp - q11EdgeS001G038082P08AtanDown)) = q11EdgeS001G038082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6e47904c36e8302b : q11EdgeS001G038082P08AtanShifted.lo = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_90cc8497fd8740a8 : q11EdgeS001G038082P08AtanShifted.hi = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanShifted_exact : atanS q11EdgeS001G038082P08AtanReduced = q11EdgeS001G038082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G038082P08AtanReduced q11EdgeS001G038082P08AtanRatio q11EdgeS001G038082P08AtanIndex q11EdgeS001G038082P08AtanSeries q11EdgeS001G038082P08AtanShifted
    q11EdgeS001G038082P08AtanIndex_exact q11EdgeS001G038082P08AtanRatio_exact q11EdgeS001G038082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P08AtanSeries.lo = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_21829ae8063c7d3e
  have hBridge5 : q11EdgeS001G038082P08AtanSeries.hi = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c9714218a49503b7
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt8 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt9 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G038082P08AtanSeries.lo) = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt13 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt14 : ((0 : Int) * ((715 * 2 ^ 520 : Nat) : Int) + (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * 1) * (((715 * 2 ^ 520 : Nat) : Int) : Int) = (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * 1 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G038082P08AtanSeries.hi) = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G038082P08AtanShifted.lo = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e47904c36e8302b
  have hBridge17 : q11EdgeS001G038082P08AtanShifted.hi = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cc8497fd8740a8
  have hInt18 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt19 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt20 : (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G038082P08AtanSeries.lo) = q11EdgeS001G038082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt23 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt24 : (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * ((715 * 2 ^ 520 : Nat) : Int) = (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G038082P08AtanSeries.hi) = q11EdgeS001G038082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G038082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_67f274443faead9a : q11EdgeS001G038082P08AtanPositive.lo = N3.frac (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_bcd5e6d9ab7b94b7 : q11EdgeS001G038082P08AtanPositive.hi = N3.frac (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G038082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G038082P08AtanPositive_exact : atanP q11EdgeS001G038082P08AtanMagnitude = q11EdgeS001G038082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G038082P08AtanMagnitude q11EdgeS001G038082P08AtanReduced q11EdgeS001G038082P08AtanShifted q11EdgeS001G038082P08AtanPositive
    q11EdgeS001G038082P08AtanReduced_exact q11EdgeS001G038082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P08AtanMagnitude = N3.frac (205591402213371550313) (24650871025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt7 : (1 : Int) * 24650871025000000000 < (205591402213371550313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180940531188371550312 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G038082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G038082P08AtanShifted.lo = N3.frac (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e47904c36e8302b
  have hBridge24 : q11EdgeS001G038082P08AtanShifted.hi = N3.frac (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107) (((715 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_90cc8497fd8740a8
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt32 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt33 : ((157079632679489661923 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (292861809801051777125396921952328522608699130799518564187413447432392265344692428750126546109765703379868701755156123108351538944760259949844169777365220864107 : Int) * 100000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489 : Int) * 100000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P08AtanShifted.hi) = N3.frac (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((715 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 715 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 714)
  have hInt42 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt43 : ((314159265358979323847 : Int) * ((715 * 2 ^ 520 : Nat) : Int) - (292861809798420016371056104313651706585794271932690073480923555296168830321655588282056068931509914809032674133547603499620717250096616386834939423087332675477 : Int) * 200000000000000000000) * (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) = (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623 : Int) * 200000000000000000000 * ((715 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P08AtanShifted.lo) = N3.frac (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G038082P08AtanPositive.lo = N3.frac (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f274443faead9a
  have hBridge46 : q11EdgeS001G038082P08AtanPositive.hi = N3.frac (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd5e6d9ab7b94b7
  have hInt47 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt48 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt49 : (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G038082P08AtanShifted.hi) = q11EdgeS001G038082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt52 : (((13637542724609375 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt53 : (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) = (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G038082P08AtanShifted.lo) = q11EdgeS001G038082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G038082P08AtanValue_exact : atanI q11EdgeS001G038082P08AtanArgument = q11EdgeS001G038082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G038082P08AtanArgument q11EdgeS001G038082P08AtanMagnitude q11EdgeS001G038082P08AtanPositive q11EdgeS001G038082P08AtanValue
    q11EdgeS001G038082P08AtanMagnitude_exact q11EdgeS001G038082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P08AtanArgument = N3.frac (205591402213371550313) (24650871025000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24650871025000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24650871024999999999 rfl
  have hInt7 : (0 : Int) * 24650871025000000000 ≤ (205591402213371550313 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 205591402213371550313 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G038082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G038082P08AtanPositive.lo = N3.frac (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_67f274443faead9a
  have hBridge10 : q11EdgeS001G038082P08AtanPositive.hi = N3.frac (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623) (((13637542724609375 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bcd5e6d9ab7b94b7
  have hInt11 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt12 : (1595901289702 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) ≤ (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 35279294667671251041120198189648181996052926875978192204624395335330005442767343675151719288517171142505356170692711841417474941759380995945493354011375029843059503964094464 rfl
  have hInt13 : (67942272460318573945524836172778775532853966420081356193854421349628372596240620140680962062181240106550309978787986000732197275549008820517346140570405179663536263096687489 : Int) * 1099511627776 < ((1595901289702 : Int)+1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11530191025243577700068414474986485880645054382437634284986671228444707845819502459679043031743258304752323412331397174014331826846780124717104590516701770156940496035905535 rfl
  have hBridge14 : (rdn q11EdgeS001G038082P08AtanPositive.lo) = N3.frac (1595901289702) 1099511627776 := root129_rdn_cert (1595901289702 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((13637542724609375 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 13637542724609375 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 13637542724609374)
  have hInt16 : ((1595901289704 : Int)-1) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) < (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 43661832526967835273666039382446022581864137365875943614535452239236071520526980708064898279565038927505734761534680700295557628720067253002987057312402898188546876477800447 rfl
  have hInt17 : (67942272460368770798525699123221285773188191245848615430807374835789215366670792944585774600682580949064445396331223107546633975440593514364059891558934035739680978893546623 : Int) * 1099511627776 ≤ (1595901289704 : Int) * ((13637542724609375 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3147653165946993467522573282188645294833843892539882875075614324538641768059865426765864040695390519751944821489428315136249139886093867659610887215673901811453123522199552 rfl
  have hBridge18 : (rup q11EdgeS001G038082P08AtanPositive.hi) = N3.frac (1595901289704) 1099511627776 := root129_rup_cert (1595901289704 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G038082P08AtanValue.lo = N3.frac (797950644851) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G038082P08AtanValue.hi = N3.frac (199487661213) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1595901289702 : Int) * 549755813888 = (797950644851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G038082P08AtanPositive.lo) = q11EdgeS001G038082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1595901289704 : Int) * 137438953472 = (199487661213 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G038082P08AtanPositive.hi) = q11EdgeS001G038082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G038082P08 : EV := ⟨⟨((-107455345911 : Rat) / 137438953472), ((-859642765209 : Rat) / 1099511627776)⟩, ⟨((19847812195 : Rat) / 137438953472), ((317564998743 : Rat) / 2199023255552)⟩, ⟨((797950644851 : Rat) / 549755813888), ((199487661213 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS001G038082P08AtU_exact : edge q11EdgeS001G038082P08U q11EdgeS001G038082Y = q11EdgeS001G038082P08 := by
  refine q11Edge082_exact q11EdgeS001G038082P08U q11EdgeS001G038082Y q11EdgeS001G038082P08LogArgument q11EdgeS001G038082P08AtanArgument q11EdgeS001G038082P08LogValue q11EdgeS001G038082P08AtanValue q11EdgeS001G038082P08
    q11EdgeS001G038082P08LogArgument_exact q11EdgeS001G038082P08AtanArgument_exact q11EdgeS001G038082P08LogValue_exact q11EdgeS001G038082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G038082P08U = N3.frac (1439139815493600852191) (1254542340027424045000) := rfl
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
  have hInt18 : (0 : Int) * 1254542340027424045000 ≤ (1439139815493600852191 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1439139815493600852191 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G038082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (250908468005484809 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 250908468005484808 rfl
  have hInt22 : (0 : Int) * 250908468005484809 ≤ (34511219435000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 34511219435000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G038082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G038082P08LogValue.lo = N3.frac (19847812195) (68719476736) := rfl
  have hBridge25 : q11EdgeS001G038082P08LogValue.hi = N3.frac (317564998743) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (19847812195 : Int) * (137438953472 : Int) = (19847812195 : Int) * 2 * 68719476736 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.lo) = N3.frac (19847812195) (137438953472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (317564998743 : Int) * (2199023255552 : Int) = (317564998743 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.hi) = N3.frac (317564998743) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G038082P08AtanValue.lo = N3.frac (797950644851) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G038082P08AtanValue.hi = N3.frac (199487661213) (137438953472) := rfl
  have hInt38 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((19847812195 : Int) * 1 - (1 : Int) * 137438953472) * (137438953472 : Int) = (-117591141277 : Int) * 137438953472 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.lo) - (1 : Rat)) = N3.frac (-117591141277) (137438953472) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (172422986299683136524769034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (1439139815493600852191 : Int) * (-117591141277 : Int) * (172422986299683136524769034240000 : Int) = (-169230093361063731299439475987907 : Int) * 1254542340027424045000 * 137438953472 := rfl
  have hBridge47 : (q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.lo) - (1 : Rat))) = N3.frac (-169230093361063731299439475987907) (172422986299683136524769034240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (34511219435000000 : Int) * (797950644851 : Int) * (2155287328746039206559612928 : Int) = (430285153168009591862265625 : Int) * 250908468005484809 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.lo) = N3.frac (430285153168009591862265625) (2155287328746039206559612928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (172422986299683136524769034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2155287328746039206559612928 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (172422986299683136524769034240000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-169230093361063731299439475987907 : Int) * 2155287328746039206559612928 + (430285153168009591862265625 : Int) * 172422986299683136524769034240000) * (172422986299683136524769034240000 : Int) = (-134807281107622963950458225987907 : Int) * 172422986299683136524769034240000 * 2155287328746039206559612928 := rfl
  have hBridge57 : ((q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.lo)) = N3.frac (-134807281107622963950458225987907) (172422986299683136524769034240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((317564998743 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1881458256809 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1881458256809) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1254542340027424045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (1439139815493600852191 : Int) * (-1881458256809 : Int) * (2758767780794930184396304547840000 : Int) = (-2707681488563016149257715728318519 : Int) * 1254542340027424045000 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.hi) - (1 : Rat))) = N3.frac (-2707681488563016149257715728318519) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (250908468005484809 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (34511219435000000 : Int) * (199487661213 : Int) * (538821832186509801639903232 : Int) = (107571288292137207416484375 : Int) * 250908468005484809 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.hi) = N3.frac (107571288292137207416484375) (538821832186509801639903232) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538821832186509801639903232 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2758767780794930184396304547840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2707681488563016149257715728318519 : Int) * 538821832186509801639903232 + (107571288292137207416484375 : Int) * 2758767780794930184396304547840000) * (2758767780794930184396304547840000 : Int) = (-2156916492507273647285315728318519 : Int) * 2758767780794930184396304547840000 * 538821832186509801639903232 := rfl
  have hBridge77 : ((q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.hi)) = N3.frac (-2156916492507273647285315728318519) (2758767780794930184396304547840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (172422986299683136524769034240000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-859642767288 : Int) * 172422986299683136524769034240000 ≤ (-134807281107622963950458225987907 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 21185424453868472071932679815168 rfl
  have hInt80 : (-134807281107622963950458225987907 : Int) * 1099511627776 < ((-859642767288 : Int)+1) * 172422986299683136524769034240000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 151237561845814664452836354424831 rfl
  have hBridge81 : (rdn ((q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.lo))) = N3.frac (-859642767288) 1099511627776 := root129_rdn_cert (-859642767288 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2758767780794930184396304547840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-859642765209 : Int)-1) * 2758767780794930184396304547840000 < (-2156916492507273647285315728318519 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1235960216788456064886527550816255 rfl
  have hInt84 : (-2156916492507273647285315728318519 : Int) * 1099511627776 ≤ (-859642765209 : Int) * 2758767780794930184396304547840000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1522807564006474119509776997023744 rfl
  have hBridge85 : (rup ((q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.hi))) = N3.frac (-859642765209) 1099511627776 := root129_rup_cert (-859642765209 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G038082P08.g.lo = N3.frac (-107455345911) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-859642767288 : Int) * 137438953472 = (-107455345911 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.lo))) = q11EdgeS001G038082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G038082P08.g.hi = N3.frac (-859642765209) (1099511627776) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-859642765209 : Int) * 1099511627776 = (-859642765209 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G038082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G038082Y * q11EdgeS001G038082P08AtanValue.hi))) = q11EdgeS001G038082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G038082P08.l.lo = N3.frac (19847812195) (137438953472) := rfl
  have hInt97 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (19847812195 : Int) * 137438953472 = (19847812195 : Int) * 137438953472 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.lo) = q11EdgeS001G038082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G038082P08.l.hi = N3.frac (317564998743) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (317564998743 : Int) * 2199023255552 = (317564998743 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G038082P08LogValue.hi) = q11EdgeS001G038082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G038082P08.a.lo = N3.frac (797950644851) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (797950644851 : Int) * 549755813888 = (797950644851 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G038082P08AtanValue.lo = q11EdgeS001G038082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G038082P08.a.hi = N3.frac (199487661213) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (199487661213 : Int) * 137438953472 = (199487661213 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS001G038082P08AtanValue.hi = q11EdgeS001G038082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G038082P08_exact : edge (q11EdgeS001G038082X - pinnedEdge 8) q11EdgeS001G038082Y = q11EdgeS001G038082P08 := by
  rw [q11EdgeS001G038082P08U_exact]
  exact q11EdgeS001G038082P08AtU_exact

end Li2Lean.P0.Q11Data
end
