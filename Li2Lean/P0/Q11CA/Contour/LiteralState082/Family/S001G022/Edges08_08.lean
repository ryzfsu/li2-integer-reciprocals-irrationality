/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G022.Coordinates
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
def q11EdgeS001G022082P08U : Rat := ((360367962470324628431 : Rat) / 313219209776942845000)
def q11EdgeS001G022082P08LogArgument : Rat := ((131043695872283916581034961352758213521761 : Rat) / 98106273373292528301859394396694025000000)
def q11EdgeS001G022082P08AtanArgument : Rat := ((360367962470324628431 : Rat) / 34331144712500000000)
theorem q11EdgeS001G022082P08U_exact : q11EdgeS001G022082X - pinnedEdge 8 = q11EdgeS001G022082P08U := by
  have hBridge1 : q11EdgeS001G022082X = N3.frac (751891974691503184681) (313219209776942845000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((751891974691503184681 : Int) * 32 - (40 : Int) * 313219209776942845000) * (313219209776942845000 : Int) = (360367962470324628431 : Int) * 313219209776942845000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G022082X - pinnedEdge 8) = N3.frac (360367962470324628431) (313219209776942845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G022082P08U = N3.frac (360367962470324628431) (313219209776942845000) := rfl
  have hInt9 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (360367962470324628431 : Int) * 313219209776942845000 = (360367962470324628431 : Int) * 313219209776942845000 := rfl
  have hBridge12 : (q11EdgeS001G022082X - pinnedEdge 8) = q11EdgeS001G022082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G022082P08LogArgument_exact : q11EdgeS001G022082P08U ^ 2 + q11EdgeS001G022082Y ^ 2 = q11EdgeS001G022082P08LogArgument := by
  have hBridge1 : q11EdgeS001G022082P08U = N3.frac (360367962470324628431) (313219209776942845000) := rfl
  have hInt2 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (360367962470324628431 : Int) * (360367962470324628431 : Int) * (98106273373292528301859394396694025000000 : Int) = (129865068375013299873378711352758213521761 : Int) * 313219209776942845000 * 313219209776942845000 := rfl
  have hBridge6 : (q11EdgeS001G022082P08U * q11EdgeS001G022082P08U) = N3.frac (129865068375013299873378711352758213521761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08U ^ 2) = (q11EdgeS001G022082P08U * q11EdgeS001G022082P08U) := pow_two q11EdgeS001G022082P08U
  have hBridge8 : (q11EdgeS001G022082P08U ^ 2) = N3.frac (129865068375013299873378711352758213521761) (98106273373292528301859394396694025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt10 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (6866228942500000 : Int) * (6866228942500000 : Int) * (3924250934931701132074375775867761 : Int) = (47145099890824668306250000000000 : Int) * 62643841955388569 * 62643841955388569 := rfl
  have hBridge14 : (q11EdgeS001G022082Y * q11EdgeS001G022082Y) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G022082Y ^ 2) = (q11EdgeS001G022082Y * q11EdgeS001G022082Y) := pow_two q11EdgeS001G022082Y
  have hBridge16 : (q11EdgeS001G022082Y ^ 2) = N3.frac (47145099890824668306250000000000) (3924250934931701132074375775867761) := hBridge15.trans hBridge14
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3924250934931701132074375775867761 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((129865068375013299873378711352758213521761 : Int) * 3924250934931701132074375775867761 + (47145099890824668306250000000000 : Int) * 98106273373292528301859394396694025000000) * (98106273373292528301859394396694025000000 : Int) = (131043695872283916581034961352758213521761 : Int) * 98106273373292528301859394396694025000000 * 3924250934931701132074375775867761 := rfl
  have hBridge21 : ((q11EdgeS001G022082P08U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = N3.frac (131043695872283916581034961352758213521761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G022082P08LogArgument = N3.frac (131043695872283916581034961352758213521761) (98106273373292528301859394396694025000000) := rfl
  have hInt23 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (131043695872283916581034961352758213521761 : Int) * 98106273373292528301859394396694025000000 = (131043695872283916581034961352758213521761 : Int) * 98106273373292528301859394396694025000000 := rfl
  have hBridge26 : ((q11EdgeS001G022082P08U ^ 2) + (q11EdgeS001G022082Y ^ 2)) = q11EdgeS001G022082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G022082P08AtanArgument_exact : q11EdgeS001G022082P08U / q11EdgeS001G022082Y = q11EdgeS001G022082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G022082P08U = N3.frac (360367962470324628431) (313219209776942845000) := rfl
  have hBridge2 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
  have hInt3 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (6866228942500000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (360367962470324628431 : Int) * 62643841955388569 * (34331144712500000000 : Int) = (360367962470324628431 : Int) * 313219209776942845000 * (6866228942500000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G022082P08U / q11EdgeS001G022082Y) = N3.frac (360367962470324628431) (34331144712500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G022082P08AtanArgument = N3.frac (360367962470324628431) (34331144712500000000) := rfl
  have hInt10 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (360367962470324628431 : Int) * 34331144712500000000 = (360367962470324628431 : Int) * 34331144712500000000 := rfl
  have hBridge13 : (q11EdgeS001G022082P08U / q11EdgeS001G022082Y) = q11EdgeS001G022082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G022082P08LogK : Int := 1
def q11EdgeS001G022082P08LogDown : Rat := ((183581618183 : Rat) / 274877906944)
def q11EdgeS001G022082P08LogUp : Rat := ((734326472733 : Rat) / 1099511627776)
def q11EdgeS001G022082P08LogY : Rat := ((-91296288761 : Rat) / 458459525127)
theorem q11EdgeS001G022082P08LogK_exact : logRed q11EdgeS001G022082P08LogArgument = q11EdgeS001G022082P08LogK := by
  have hBridge1 : q11EdgeS001G022082P08LogArgument = N3.frac (131043695872283916581034961352758213521761) (98106273373292528301859394396694025000000) := rfl
  have hInt2 : (98106273373292528301859394396694025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-20853682928467825914447708992599943640159 : Int) * 131043695872283916581034961352758213521761 + (27854933120302494890128421337977882597980 : Int) * 98106273373292528301859394396694025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G022082P08LogArgument.num = (131043695872283916581034961352758213521761 : Int) ∧ q11EdgeS001G022082P08LogArgument.den = (98106273373292528301859394396694025000000 : Nat) := N3.canonical hInt2 (-20853682928467825914447708992599943640159) (27854933120302494890128421337977882597980) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 131043695872283916581034961352758213521761 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (131043695872283916581034961352758213521761 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 131043695872283916581034961352758213521761 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 98106273373292528301859394396694025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (98106273373292528301859394396694025000000 : Nat) < 2 ^ (136 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 98106273373292528301859394396694025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 0 rfl
  have hInt13 : ((2 : Int) ^ 0) = 1 := rfl
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (131043695872283916581034961352758213521761 : Int) * 1 * (98106273373292528301859394396694025000000 : Int) = (131043695872283916581034961352758213521761 : Int) * 98106273373292528301859394396694025000000 * (1 : Int) := rfl
  have hBridge22 : (q11EdgeS001G022082P08LogArgument / pow2z (0 : Int)) = N3.frac (131043695872283916581034961352758213521761) (98106273373292528301859394396694025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt41 : (4 : Int) * 98106273373292528301859394396694025000000 < (131043695872283916581034961352758213521761 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 705994123681636535667306471498540565282 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS001G022082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (136 : Int) - 136 = 0 := rfl
  have he : (Nat.log2 q11EdgeS001G022082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G022082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 131043695872283916581034961352758213521761 : Int) - (Nat.log2 98106273373292528301859394396694025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS001G022082P08LogArgument (0) he hBridge42
theorem q11EdgeS001G022082P08LogDown_exact : rdn (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK) = q11EdgeS001G022082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogArgument = N3.frac (131043695872283916581034961352758213521761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196212546746585056603718788793388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131043695872283916581034961352758213521761 : Int) * 1 * (196212546746585056603718788793388050000000 : Int) = (131043695872283916581034961352758213521761 : Int) * 98106273373292528301859394396694025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK) = N3.frac (131043695872283916581034961352758213521761) (196212546746585056603718788793388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196212546746585056603718788793388050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734326472732 : Int) * 196212546746585056603718788793388050000000 ≤ (131043695872283916581034961352758213521761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 135514440608965279052497216445558108033536 rfl
  have hInt18 : (131043695872283916581034961352758213521761 : Int) * 1099511627776 < ((734326472732 : Int)+1) * 196212546746585056603718788793388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 60698106137619777551221572347829941966463 rfl
  have hBridge19 : (rdn (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK)) = N3.frac (734326472732) 1099511627776 := root129_rdn_cert (734326472732 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P08LogDown = N3.frac (183581618183) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734326472732 : Int) * 274877906944 = (183581618183 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK)) = q11EdgeS001G022082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P08LogUp_exact : rup (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK) = q11EdgeS001G022082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G022082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G022082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogArgument = N3.frac (131043695872283916581034961352758213521761) (98106273373292528301859394396694025000000) := rfl
  have hInt10 : (98106273373292528301859394396694025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (196212546746585056603718788793388050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (131043695872283916581034961352758213521761 : Int) * 1 * (196212546746585056603718788793388050000000 : Int) = (131043695872283916581034961352758213521761 : Int) * 98106273373292528301859394396694025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK) = N3.frac (131043695872283916581034961352758213521761) (196212546746585056603718788793388050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (196212546746585056603718788793388050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734326472733 : Int)-1) * 196212546746585056603718788793388050000000 < (131043695872283916581034961352758213521761 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 135514440608965279052497216445558108033535 rfl
  have hInt18 : (131043695872283916581034961352758213521761 : Int) * 1099511627776 ≤ (734326472733 : Int) * 196212546746585056603718788793388050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 60698106137619777551221572347829941966464 rfl
  have hBridge19 : (rup (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK)) = N3.frac (734326472733) 1099511627776 := root129_rup_cert (734326472733 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G022082P08LogUp = N3.frac (734326472733) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734326472733 : Int) * 1099511627776 = (734326472733 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G022082P08LogArgument / pow2z q11EdgeS001G022082P08LogK)) = q11EdgeS001G022082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G022082P08LogY_exact : logCoordinate q11EdgeS001G022082P08LogDown = q11EdgeS001G022082P08LogY := by
  have hBridge1 : q11EdgeS001G022082P08LogDown = N3.frac (183581618183) (274877906944) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((183581618183 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-91296288761 : Int) * 274877906944 * 1 := rfl
  have hBridge7 : (q11EdgeS001G022082P08LogDown - (1 : Rat)) = N3.frac (-91296288761) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((183581618183 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (458459525127 : Int) * 274877906944 * 1 := rfl
  have hBridge13 : (q11EdgeS001G022082P08LogDown + (1 : Rat)) = N3.frac (458459525127) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-91296288761 : Int) * 274877906944 * (458459525127 : Int) = (-91296288761 : Int) * 274877906944 * (458459525127 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G022082P08LogDown - (1 : Rat)) / (q11EdgeS001G022082P08LogDown + (1 : Rat))) = N3.frac (-91296288761) (458459525127) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G022082P08LogDown = ((q11EdgeS001G022082P08LogDown - (1 : Rat)) / (q11EdgeS001G022082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G022082P08LogDown = N3.frac (-91296288761) (458459525127) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt23 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-91296288761 : Int) * 458459525127 = (-91296288761 : Int) * 458459525127 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G022082P08LogDown = q11EdgeS001G022082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G022082P08LogH0 : Rat := ((17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412 : Rat) / 17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985)
def q11EdgeS001G022082P08LogH1 : Rat := ((28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987 : Rat) / 83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465)
def q11EdgeS001G022082P08LogH2 : Rat := ((81764645454013338811526179157894515424481533970186785273105945183485792 : Rat) / 397213702202483776937454170736292267730327703396799736470434977979600585)
def q11EdgeS001G022082P08LogH3 : Rat := ((55714494913149454719473220590689313071921875935 : Rat) / 377965549250761686272983585690827335339532026373)
def q11EdgeS001G022082P08LogH4 : Rat := ((29469772951237096818068 : Rat) / 256892944219601976447491)
def q11EdgeS001G022082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P08LogP1 : Rat := ((8335012341531894915121 : Rat) / 210185136179674344366129)
def q11EdgeS001G022082P08LogP2 : Rat := ((69472430733489001644580277217253575794444641 : Rat) / 44177791470868249044894185340486311922802444641)
def q11EdgeS001G022082P08LogP3 : Rat := ((579053567559850543343584590672940748333216702750234453468028316561 : Rat) / 9285515116421698681654772822406832232657011248236876956451726757964689)
def q11EdgeS001G022082P08LogP4 : Rat := ((4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881 : Rat) / 1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881)
def q11EdgeS001G022082P08LogP5 : Rat := ((40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601 : Rat) / 410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649)
def q11EdgeS001G022082P08LogP6 : Rat := ((335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721 : Rat) / 86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721)
theorem q11EdgeS001G022082P08LogH6_exact : hsum (q11EdgeS001G022082P08LogY ^ 2) 6 0 = q11EdgeS001G022082P08LogH6 := by
  have hBridge1 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt2 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge6 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge8 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G022082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G022082P08LogH5_exact : hsum (q11EdgeS001G022082P08LogY ^ 2) 5 1 = q11EdgeS001G022082P08LogH5 := by
  have hBridge1 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt2 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge6 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge8 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8335012341531894915121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 210185136179674344366129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH6)) = q11EdgeS001G022082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 5 0 q11EdgeS001G022082P08LogH6 q11EdgeS001G022082P08LogH5 q11EdgeS001G022082P08LogH6_exact hBridge32
theorem q11EdgeS001G022082P08LogH4_exact : hsum (q11EdgeS001G022082P08LogY ^ 2) 4 2 = q11EdgeS001G022082P08LogH4 := by
  have hBridge1 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt2 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge6 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge8 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogH4 = N3.frac (29469772951237096818068) (256892944219601976447491) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2312036497976417788027419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8335012341531894915121 : Int) * (1 : Int) * (2312036497976417788027419 : Int) = (8335012341531894915121 : Int) * 210185136179674344366129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH5) = N3.frac (8335012341531894915121) (2312036497976417788027419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2312036497976417788027419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (256892944219601976447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2312036497976417788027419 + (8335012341531894915121 : Int) * 9) * (256892944219601976447491 : Int) = (29469772951237096818068 : Int) * 9 * 2312036497976417788027419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH5)) = N3.frac (29469772951237096818068) (256892944219601976447491) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (256892944219601976447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (256892944219601976447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (29469772951237096818068 : Int) * 256892944219601976447491 = (29469772951237096818068 : Int) * 256892944219601976447491 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH5)) = q11EdgeS001G022082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 4 1 q11EdgeS001G022082P08LogH5 q11EdgeS001G022082P08LogH4 q11EdgeS001G022082P08LogH5_exact hBridge32
theorem q11EdgeS001G022082P08LogH3_exact : hsum (q11EdgeS001G022082P08LogY ^ 2) 3 3 = q11EdgeS001G022082P08LogH3 := by
  have hBridge1 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt2 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge6 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge8 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogH3 = N3.frac (55714494913149454719473220590689313071921875935) (377965549250761686272983585690827335339532026373) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P08LogH4 = N3.frac (29469772951237096818068) (256892944219601976447491) := rfl
  have hInt19 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (256892944219601976447491 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53995078464394526610426226527261047905647432339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8335012341531894915121 : Int) * (29469772951237096818068 : Int) * (53995078464394526610426226527261047905647432339 : Int) = (245630921250704015578142009061180738039206228 : Int) * 210185136179674344366129 * 256892944219601976447491 := rfl
  have hBridge23 : ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH4) = N3.frac (245630921250704015578142009061180738039206228) (53995078464394526610426226527261047905647432339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53995078464394526610426226527261047905647432339 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (377965549250761686272983585690827335339532026373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53995078464394526610426226527261047905647432339 + (245630921250704015578142009061180738039206228 : Int) * 7) * (377965549250761686272983585690827335339532026373 : Int) = (55714494913149454719473220590689313071921875935 : Int) * 7 * 53995078464394526610426226527261047905647432339 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH4)) = N3.frac (55714494913149454719473220590689313071921875935) (377965549250761686272983585690827335339532026373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (377965549250761686272983585690827335339532026373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (377965549250761686272983585690827335339532026373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (55714494913149454719473220590689313071921875935 : Int) * 377965549250761686272983585690827335339532026373 = (55714494913149454719473220590689313071921875935 : Int) * 377965549250761686272983585690827335339532026373 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH4)) = q11EdgeS001G022082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 3 2 q11EdgeS001G022082P08LogH4 q11EdgeS001G022082P08LogH3 q11EdgeS001G022082P08LogH4_exact hBridge32
theorem q11EdgeS001G022082P08LogH2_exact : hsum (q11EdgeS001G022082P08LogY ^ 2) 2 4 = q11EdgeS001G022082P08LogH2 := by
  have hBridge1 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt2 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge6 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge8 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogH2 = N3.frac (81764645454013338811526179157894515424481533970186785273105945183485792) (397213702202483776937454170736292267730327703396799736470434977979600585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P08LogH3 = N3.frac (55714494913149454719473220590689313071921875935) (377965549250761686272983585690827335339532026373) := rfl
  have hInt19 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (377965549250761686272983585690827335339532026373 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (79442740440496755387490834147258453546065540679359947294086995595920117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8335012341531894915121 : Int) * (55714494913149454719473220590689313071921875935 : Int) * (79442740440496755387490834147258453546065540679359947294086995595920117 : Int) = (464381002703316684807069002127212375683198658165367595803789917513135 : Int) * 210185136179674344366129 * 377965549250761686272983585690827335339532026373 := rfl
  have hBridge23 : ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH3) = N3.frac (464381002703316684807069002127212375683198658165367595803789917513135) (79442740440496755387490834147258453546065540679359947294086995595920117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (79442740440496755387490834147258453546065540679359947294086995595920117 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (397213702202483776937454170736292267730327703396799736470434977979600585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 79442740440496755387490834147258453546065540679359947294086995595920117 + (464381002703316684807069002127212375683198658165367595803789917513135 : Int) * 5) * (397213702202483776937454170736292267730327703396799736470434977979600585 : Int) = (81764645454013338811526179157894515424481533970186785273105945183485792 : Int) * 5 * 79442740440496755387490834147258453546065540679359947294086995595920117 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH3)) = N3.frac (81764645454013338811526179157894515424481533970186785273105945183485792) (397213702202483776937454170736292267730327703396799736470434977979600585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (397213702202483776937454170736292267730327703396799736470434977979600585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (397213702202483776937454170736292267730327703396799736470434977979600585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (81764645454013338811526179157894515424481533970186785273105945183485792 : Int) * 397213702202483776937454170736292267730327703396799736470434977979600585 = (81764645454013338811526179157894515424481533970186785273105945183485792 : Int) * 397213702202483776937454170736292267730327703396799736470434977979600585 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH3)) = q11EdgeS001G022082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 2 3 q11EdgeS001G022082P08LogH3 q11EdgeS001G022082P08LogH2 q11EdgeS001G022082P08LogH3_exact hBridge32
theorem q11EdgeS001G022082P08LogH1_exact : hsum (q11EdgeS001G022082P08LogY ^ 2) 1 5 = q11EdgeS001G022082P08LogH1 := by
  have hBridge1 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt2 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge6 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge8 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogH1 = N3.frac (28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987) (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P08LogH2 = N3.frac (81764645454013338811526179157894515424481533970186785273105945183485792) (397213702202483776937454170736292267730327703396799736470434977979600585) := rfl
  have hInt19 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (397213702202483776937454170736292267730327703396799736470434977979600585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8335012341531894915121 : Int) * (81764645454013338811526179157894515424481533970186785273105945183485792 : Int) * (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) = (681509328960180926126346059681586305718926181706893612122959486802178125235569726106749460832 : Int) * 210185136179674344366129 * 397213702202483776937454170736292267730327703396799736470434977979600585 := rfl
  have hBridge23 : ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH2) = N3.frac (681509328960180926126346059681586305718926181706893612122959486802178125235569726106749460832) (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 + (681509328960180926126346059681586305718926181706893612122959486802178125235569726106749460832 : Int) * 3) * (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) = (28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987 : Int) * 3 * 83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH2)) = N3.frac (28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987) (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987 : Int) * 83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 = (28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987 : Int) * 83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH2)) = q11EdgeS001G022082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 1 4 q11EdgeS001G022082P08LogH2 q11EdgeS001G022082P08LogH1 q11EdgeS001G022082P08LogH2_exact hBridge32
theorem q11EdgeS001G022082P08LogH0_exact : hsum (q11EdgeS001G022082P08LogY ^ 2) 0 6 = q11EdgeS001G022082P08LogH0 := by
  have hBridge1 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt2 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge6 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge8 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G022082P08LogH0 = N3.frac (17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412) (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G022082P08LogH1 = N3.frac (28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987) (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465) := rfl
  have hInt19 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (8335012341531894915121 : Int) * (28510981358914068829415196638197386423081528827457215371951710117623686445644779240968223655987 : Int) * (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) = (237639381495734560061615099669071475674271913423952137345655679310971259415487908303916104995991359662926349668479427 : Int) * 210185136179674344366129 * 83488416089861663709866551735547400352087807937250965279486251892464524961227628544584422585465 := rfl
  have hBridge23 : ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH1) = N3.frac (237639381495734560061615099669071475674271913423952137345655679310971259415487908303916104995991359662926349668479427) (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 + (237639381495734560061615099669071475674271913423952137345655679310971259415487908303916104995991359662926349668479427 : Int) * 1) * (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) = (17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412 : Int) * 1 * 17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH1)) = N3.frac (17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412) (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412 : Int) * 17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 = (17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412 : Int) * 17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G022082P08LogY ^ 2) * q11EdgeS001G022082P08LogH1)) = q11EdgeS001G022082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 0 5 q11EdgeS001G022082P08LogH1 q11EdgeS001G022082P08LogH0 q11EdgeS001G022082P08LogH1_exact hBridge32
theorem q11EdgeS001G022082P08LogP0_exact : (q11EdgeS001G022082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P08LogP0 := by
  have hBridge1 : q11EdgeS001G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G022082P08LogP1_exact : (q11EdgeS001G022082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P08LogP1 := by
  have hBridge1 : q11EdgeS001G022082P08LogP1 = N3.frac (8335012341531894915121) (210185136179674344366129) := rfl
  have hBridge2 : q11EdgeS001G022082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt4 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge8 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge10 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (8335012341531894915121 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 1 * 210185136179674344366129 := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogP0 * (q11EdgeS001G022082P08LogY ^ 2)) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8335012341531894915121 : Int) * 210185136179674344366129 = (8335012341531894915121 : Int) * 210185136179674344366129 := rfl
  have hBridge19 : (q11EdgeS001G022082P08LogP0 * (q11EdgeS001G022082P08LogY ^ 2)) = q11EdgeS001G022082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 0 q11EdgeS001G022082P08LogP0 q11EdgeS001G022082P08LogP1 q11EdgeS001G022082P08LogP0_exact hBridge19
theorem q11EdgeS001G022082P08LogP2_exact : (q11EdgeS001G022082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P08LogP2 := by
  have hBridge1 : q11EdgeS001G022082P08LogP2 = N3.frac (69472430733489001644580277217253575794444641) (44177791470868249044894185340486311922802444641) := rfl
  have hBridge2 : q11EdgeS001G022082P08LogP1 = N3.frac (8335012341531894915121) (210185136179674344366129) := rfl
  have hBridge3 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt4 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge8 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge10 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge9.trans hBridge8
  have hInt11 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (44177791470868249044894185340486311922802444641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (8335012341531894915121 : Int) * (8335012341531894915121 : Int) * (44177791470868249044894185340486311922802444641 : Int) = (69472430733489001644580277217253575794444641 : Int) * 210185136179674344366129 * 210185136179674344366129 := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogP1 * (q11EdgeS001G022082P08LogY ^ 2)) = N3.frac (69472430733489001644580277217253575794444641) (44177791470868249044894185340486311922802444641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44177791470868249044894185340486311922802444641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (44177791470868249044894185340486311922802444641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (69472430733489001644580277217253575794444641 : Int) * 44177791470868249044894185340486311922802444641 = (69472430733489001644580277217253575794444641 : Int) * 44177791470868249044894185340486311922802444641 := rfl
  have hBridge19 : (q11EdgeS001G022082P08LogP1 * (q11EdgeS001G022082P08LogY ^ 2)) = q11EdgeS001G022082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 1 q11EdgeS001G022082P08LogP1 q11EdgeS001G022082P08LogP2 q11EdgeS001G022082P08LogP1_exact hBridge19
theorem q11EdgeS001G022082P08LogP3_exact : (q11EdgeS001G022082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P08LogP3 := by
  have hBridge1 : q11EdgeS001G022082P08LogP3 = N3.frac (579053567559850543343584590672940748333216702750234453468028316561) (9285515116421698681654772822406832232657011248236876956451726757964689) := rfl
  have hBridge2 : q11EdgeS001G022082P08LogP2 = N3.frac (69472430733489001644580277217253575794444641) (44177791470868249044894185340486311922802444641) := rfl
  have hBridge3 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt4 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge8 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge10 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge9.trans hBridge8
  have hInt11 : (44177791470868249044894185340486311922802444641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (9285515116421698681654772822406832232657011248236876956451726757964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (69472430733489001644580277217253575794444641 : Int) * (8335012341531894915121 : Int) * (9285515116421698681654772822406832232657011248236876956451726757964689 : Int) = (579053567559850543343584590672940748333216702750234453468028316561 : Int) * 44177791470868249044894185340486311922802444641 * 210185136179674344366129 := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogP2 * (q11EdgeS001G022082P08LogY ^ 2)) = N3.frac (579053567559850543343584590672940748333216702750234453468028316561) (9285515116421698681654772822406832232657011248236876956451726757964689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9285515116421698681654772822406832232657011248236876956451726757964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (9285515116421698681654772822406832232657011248236876956451726757964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (579053567559850543343584590672940748333216702750234453468028316561 : Int) * 9285515116421698681654772822406832232657011248236876956451726757964689 = (579053567559850543343584590672940748333216702750234453468028316561 : Int) * 9285515116421698681654772822406832232657011248236876956451726757964689 := rfl
  have hBridge19 : (q11EdgeS001G022082P08LogP2 * (q11EdgeS001G022082P08LogY ^ 2)) = q11EdgeS001G022082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 2 q11EdgeS001G022082P08LogP2 q11EdgeS001G022082P08LogP3 q11EdgeS001G022082P08LogP2_exact hBridge19
theorem q11EdgeS001G022082P08LogP4_exact : (q11EdgeS001G022082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P08LogP4 := by
  have hBridge1 : q11EdgeS001G022082P08LogP4 = N3.frac (4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881) (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881) := rfl
  have hBridge2 : q11EdgeS001G022082P08LogP3 = N3.frac (579053567559850543343584590672940748333216702750234453468028316561) (9285515116421698681654772822406832232657011248236876956451726757964689) := rfl
  have hBridge3 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt4 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge8 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge10 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge9.trans hBridge8
  have hInt11 : (9285515116421698681654772822406832232657011248236876956451726757964689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (579053567559850543343584590672940748333216702750234453468028316561 : Int) * (8335012341531894915121 : Int) * (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 : Int) = (4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881 : Int) * 9285515116421698681654772822406832232657011248236876956451726757964689 * 210185136179674344366129 := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogP3 * (q11EdgeS001G022082P08LogY ^ 2)) = N3.frac (4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881) (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881 : Int) * 1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 = (4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881 : Int) * 1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 := rfl
  have hBridge19 : (q11EdgeS001G022082P08LogP3 * (q11EdgeS001G022082P08LogY ^ 2)) = q11EdgeS001G022082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 3 q11EdgeS001G022082P08LogP3 q11EdgeS001G022082P08LogP4 q11EdgeS001G022082P08LogP3_exact hBridge19
theorem q11EdgeS001G022082P08LogP5_exact : (q11EdgeS001G022082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P08LogP5 := by
  have hBridge1 : q11EdgeS001G022082P08LogP5 = N3.frac (40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601) (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649) := rfl
  have hBridge2 : q11EdgeS001G022082P08LogP4 = N3.frac (4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881) (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881) := rfl
  have hBridge3 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt4 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge8 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge10 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge9.trans hBridge8
  have hInt11 : (1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4826418632019427183052091910275576289515003745256691330633641709363616424825437613618881 : Int) * (8335012341531894915121 : Int) * (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 : Int) = (40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601 : Int) * 1951677259243519411399477832779030138100753951779892694845133161122547336755970537405869618881 * 210185136179674344366129 := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogP4 * (q11EdgeS001G022082P08LogY ^ 2)) = N3.frac (40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601) (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601 : Int) * 410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 = (40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601 : Int) * 410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 := rfl
  have hBridge19 : (q11EdgeS001G022082P08LogP4 * (q11EdgeS001G022082P08LogY ^ 2)) = q11EdgeS001G022082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 4 q11EdgeS001G022082P08LogP4 q11EdgeS001G022082P08LogP5 q11EdgeS001G022082P08LogP4_exact hBridge19
theorem q11EdgeS001G022082P08LogP6_exact : (q11EdgeS001G022082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P08LogP6 := by
  have hBridge1 : q11EdgeS001G022082P08LogP6 = N3.frac (335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721) (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721) := rfl
  have hBridge2 : q11EdgeS001G022082P08LogP5 = N3.frac (40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601) (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649) := rfl
  have hBridge3 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hInt4 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge8 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge10 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge9.trans hBridge8
  have hInt11 : (410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (40228258863281410851106438272365725640332063519606685492998419938982755561459407389447090422347916503137999601 : Int) * (8335012341531894915121 : Int) * (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 : Int) = (335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721 : Int) * 410213550512872716572502128355683527648199107514430085755581608356564339430785221705859021293624975227847326755281649 * 210185136179674344366129 := rfl
  have hBridge15 : (q11EdgeS001G022082P08LogP5 * (q11EdgeS001G022082P08LogY ^ 2)) = N3.frac (335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721) (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721 : Int) * 86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 = (335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721 : Int) * 86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 := rfl
  have hBridge19 : (q11EdgeS001G022082P08LogP5 * (q11EdgeS001G022082P08LogY ^ 2)) = q11EdgeS001G022082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08LogY ^ 2) 5 q11EdgeS001G022082P08LogP5 q11EdgeS001G022082P08LogP6 q11EdgeS001G022082P08LogP5_exact hBridge19
def q11EdgeS001G022082P08LogPositive : QI := ⟨((9946440195 : Rat) / 34359738368), ((159143044895 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082P08LogPositive_exact : logPos q11EdgeS001G022082P08LogArgument q11EdgeS001G022082P08LogK = q11EdgeS001G022082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G022082P08LogArgument q11EdgeS001G022082P08LogK q11EdgeS001G022082P08LogDown q11EdgeS001G022082P08LogUp q11EdgeS001G022082P08LogY q11EdgeS001G022082P08LogH0 q11EdgeS001G022082P08LogP6 q11EdgeS001G022082P08LogPositive
    q11EdgeS001G022082P08LogDown_exact q11EdgeS001G022082P08LogUp_exact q11EdgeS001G022082P08LogY_exact q11EdgeS001G022082P08LogH0_exact q11EdgeS001G022082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P08LogDown = N3.frac (183581618183) (274877906944) := rfl
  have hBridge5 : q11EdgeS001G022082P08LogUp = N3.frac (734326472733) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P08LogY = N3.frac (-91296288761) (458459525127) := rfl
  have hBridge7 : q11EdgeS001G022082P08LogH0 = N3.frac (17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412) (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985) := rfl
  have hBridge8 : q11EdgeS001G022082P08LogP6 = N3.frac (335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721) (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (274877906944 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 274877906943 rfl
  have hInt11 : (0 : Int) * 274877906944 < (183581618183 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 183581618182 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G022082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (458459525127 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 458459525126 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-91296288761 : Int) * 1 < (0 : Int) * 458459525127 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 91296288760 rfl
  have hBridge16 : q11EdgeS001G022082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G022082P08LogY) = N3.frac (91296288761) (458459525127) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91296288761) (458459525127))
  have hInt18 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-91296288761 : Int) * (17785663486768622991218650590439977936180567068207905805778868925675112446176855725721218682556615299965284216422194412 : Int) * (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 : Int) = (-1623765069494002307400641491593571371700009880495836151227475999950404912757307290810480595827516744156421221097916279327232603532 : Int) * 458459525127 * 17548024105272888431157035490770906460506295154783953668433213246364141186761367817417302577560623940302357866753714985 := rfl
  have hBridge22 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0) = N3.frac (-1623765069494002307400641491593571371700009880495836151227475999950404912757307290810480595827516744156421221097916279327232603532) (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-1623765069494002307400641491593571371700009880495836151227475999950404912757307290810480595827516744156421221097916279327232603532 : Int) * (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 : Int) = (-3247530138988004614801282983187142743400019760991672302454951999900809825514614581620961191655033488312842442195832558654465207064 : Int) * 1 * 8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) = N3.frac (-3247530138988004614801282983187142743400019760991672302454951999900809825514614581620961191655033488312842442195832558654465207064) (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (39528742887525391909159574728784410832751105703403438187731154384934437544621431075683130016742475752767022112276744659643892771672292908161764867598567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (91296288761 : Int) * (335303034103790397533414158472909429831404470293251615350263477784524271204182891330033234029109706600607948990355857368923626866721 : Int) * (39528742887525391909159574728784410832751105703403438187731154384934437544621431075683130016742475752767022112276744659643892771672292908161764867598567 : Int) = (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681 : Int) * 458459525127 * 86220790977295872421983159650118621828581357822533201255376770338671854863545708878036343533776204396620277774588649635474656716897770866721 := rfl
  have hBridge32 : ((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) = N3.frac (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681) (39528742887525391909159574728784410832751105703403438187731154384934437544621431075683130016742475752767022112276744659643892771672292908161764867598567) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (458459525127 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-91296288761 : Int) * (-91296288761 : Int) * (210185136179674344366129 : Int) = (8335012341531894915121 : Int) * 458459525127 * 458459525127 := rfl
  have hBridge37 : (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) = N3.frac (8335012341531894915121) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G022082P08LogY ^ 2) = (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogY) := pow_two q11EdgeS001G022082P08LogY
  have hBridge39 : (q11EdgeS001G022082P08LogY ^ 2) = N3.frac (8335012341531894915121) (210185136179674344366129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 210185136179674344366129 - (8335012341531894915121 : Int) * 1) * (210185136179674344366129 : Int) = (201850123838142449451008 : Int) * 1 * 210185136179674344366129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2)) = N3.frac (201850123838142449451008) (210185136179674344366129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (39528742887525391909159574728784410832751105703403438187731154384934437544621431075683130016742475752767022112276744659643892771672292908161764867598567 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (210185136179674344366129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (37961207876243150578670736445610287947009741220029922041266044407691808043944433723307116454128473112924298307779131969831870922872215106883929331728384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (201850123838142449451008 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681 : Int) * 210185136179674344366129 * (37961207876243150578670736445610287947009741220029922041266044407691808043944433723307116454128473112924298307779131969831870922872215106883929331728384 : Int) = (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681 : Int) * 39528742887525391909159574728784410832751105703403438187731154384934437544621431075683130016742475752767022112276744659643892771672292908161764867598567 * (201850123838142449451008 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))) = N3.frac (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681) (37961207876243150578670736445610287947009741220029922041266044407691808043944433723307116454128473112924298307779131969831870922872215106883929331728384) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (37961207876243150578670736445610287947009741220029922041266044407691808043944433723307116454128473112924298307779131969831870922872215106883929331728384 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681 : Int) * (18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 : Int) = (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681 : Int) * 1 * 37961207876243150578670736445610287947009741220029922041266044407691808043944433723307116454128473112924298307779131969831870922872215106883929331728384 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2)))) = N3.frac (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681) (18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G022082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G022082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G022082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G022082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((734326472733 : Int) * 274877906944 - (183581618183 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := rfl
  have hBridge71 : (q11EdgeS001G022082P08LogUp - q11EdgeS001G022082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734326472732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (183581618183 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 274877906944 * (734326472732 : Int) = (1 : Int) * 1099511627776 * (183581618183 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G022082P08LogUp - q11EdgeS001G022082P08LogDown) / q11EdgeS001G022082P08LogDown) = N3.frac (1) (734326472732) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-3247530138988004614801282983187142743400019760991672302454951999900809825514614581620961191655033488312842442195832558654465207064 : Int) * 18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 - (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681 : Int) * 8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095) * (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) = (-2949814635038319325940078955466952961692100810225611034394307347091841014798914457676099348536969338916756207974015340441395897610792139417095027026574489 : Int) * 8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 * 18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) = N3.frac (-2949814635038319325940078955466952961692100810225611034394307347091841014798914457676099348536969338916756207974015340441395897610792139417095027026574489) (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G022082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-2949814635038319325940078955466952961692100810225611034394307347091841014798914457676099348536969338916756207974015340441395897610792139417095027026574489 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920) * (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 : Int) = (201738445796943381057274047396378258390581371691451406153562326386345692902725277209210336567604091060538305264747345518587682570552716019921184970395623840707055354039 : Int) * 7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) + ((q11EdgeS001G022082P08LogK : Rat) * L2.lo)) = N3.frac (201738445796943381057274047396378258390581371691451406153562326386345692902725277209210336567604091060538305264747345518587682570552716019921184970395623840707055354039) (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-3247530138988004614801282983187142743400019760991672302454951999900809825514614581620961191655033488312842442195832558654465207064 : Int) * 18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 + (30611922623979078977829561158148554101687770066078945824647354625248036400870158437922597485648291253557091009175486758500981146179578077222681 : Int) * 8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095) * (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) = (-2949814611467138905476188142538190869917714151926028083513519062113377953357926429006077351336569274967571942735055263376271093565036656858819907565110119 : Int) * 8045058798220557486895906522263915167031052456656352361109460555042830227803798908642116979301716737724846584390320913086203928095 * 18980603938121575289335368222805143973504870610014961020633022203845904021972216861653558227064236556462149153889565984915935461436107553441964665864192 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) = N3.frac (-2949814611467138905476188142538190869917714151926028083513519062113377953357926429006077351336569274967571942735055263376271093565036656858819907565110119) (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734326472732 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2949814611467138905476188142538190869917714151926028083513519062113377953357926429006077351336569274967571942735055263376271093565036656858819907565110119 : Int) * 734326472732 + (1 : Int) * 7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920) * (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) = (-2949814611457187565319554887606672380201727927807312860170792808733712108934214471458260458026021900319611474231162264024617858627889426820432936517747559 : Int) * 7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 * 734326472732 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) + ((q11EdgeS001G022082P08LogUp - q11EdgeS001G022082P08LogDown) / q11EdgeS001G022082P08LogDown)) = N3.frac (-2949814611457187565319554887606672380201727927807312860170792808733712108934214471458260458026021900319611474231162264024617858627889426820432936517747559) (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G022082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2949814611457187565319554887606672380201727927807312860170792808733712108934214471458260458026021900319611474231162264024617858627889426820432936517747559 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920) * (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 : Int) = (201738448045815352247519828377104251354063942261832394718369637782275474421436720134312528832104398342879437777819627116775698165717033675566052453675789647293812670281 : Int) * 7307532516176806486394116765779980429799375184855759992943713548480673048459303491736619917419731074237927424247482904192635152652901408075156396357713920 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) + ((q11EdgeS001G022082P08LogUp - q11EdgeS001G022082P08LogDown) / q11EdgeS001G022082P08LogDown)) + ((q11EdgeS001G022082P08LogK : Rat) * L2.hi)) = N3.frac (201738448045815352247519828377104251354063942261832394718369637782275474421436720134312528832104398342879437777819627116775698165717033675566052453675789647293812670281) (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (318286086240 : Int) * 696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 ≤ (201738445796943381057274047396378258390581371691451406153562326386345692902725277209210336567604091060538305264747345518587682570552716019921184970395623840707055354039 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 680241417493421695761176193121809332704996786963236784519251282591711709386546212047098292170962464781179602333358764729133785321791444346189029722807363087156866187264 rfl
  have hInt115 : (201738445796943381057274047396378258390581371691451406153562326386345692902725277209210336567604091060538305264747345518587682570552716019921184970395623840707055354039 : Int) * 1099511627776 < ((318286086240 : Int)+1) * 696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 16659190204714298806133831690887165193045432661831879358590051606350524391387241678394177370561571076777038315243044218680693805415492306486255269192636912843133812735 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) + ((q11EdgeS001G022082P08LogK : Rat) * L2.lo))) = N3.frac (318286086240) 1099511627776 := root129_rdn_cert (318286086240 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((318286089790 : Int)-1) * 696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 < (201738448045815352247519828377104251354063942261832394718369637782275474421436720134312528832104398342879437777819627116775698165717033675566052453675789647293812670281 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40866400017691796012316338374581586197552846969877702785225112303304044117549208161172288561244634460483879215494608069939702614797745522790162970188882433875489325055 rfl
  have hInt119 : (201738448045815352247519828377104251354063942261832394718369637782275474421436720134312528832104398342879437777819627116775698165717033675566052453675789647293812670281 : Int) * 1099511627776 ≤ (318286089790 : Int) * 696900607698135994567310024812696497898042219625068663877841334198062233777933453725492469541524035857956640648601808947814479127206936652675284992000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 656034207680444198554993686438114911700489372655190961092616221894758189660384245564320180980279401397472761433107200877874776512409191129885122021811117566124510674944 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) + ((q11EdgeS001G022082P08LogUp - q11EdgeS001G022082P08LogDown) / q11EdgeS001G022082P08LogDown)) + ((q11EdgeS001G022082P08LogK : Rat) * L2.hi))) = N3.frac (318286089790) 1099511627776 := root129_rup_cert (318286089790 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G022082P08LogPositive.lo = N3.frac (9946440195) (34359738368) := rfl
  have hBridge122 : q11EdgeS001G022082P08LogPositive.hi = N3.frac (159143044895) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (318286086240 : Int) * 34359738368 = (9946440195 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) + ((q11EdgeS001G022082P08LogK : Rat) * L2.lo))) = q11EdgeS001G022082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (318286089790 : Int) * 549755813888 = (159143044895 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G022082P08LogY * q11EdgeS001G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G022082P08LogY) * q11EdgeS001G022082P08LogP6) / ((1 : Rat) - (q11EdgeS001G022082P08LogY ^ 2))))) + ((q11EdgeS001G022082P08LogUp - q11EdgeS001G022082P08LogDown) / q11EdgeS001G022082P08LogDown)) + ((q11EdgeS001G022082P08LogK : Rat) * L2.hi))) = q11EdgeS001G022082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G022082P08LogValue : QI := ⟨((9946440195 : Rat) / 34359738368), ((159143044895 : Rat) / 549755813888)⟩
theorem q11EdgeS001G022082P08LogValue_exact : logI q11EdgeS001G022082P08LogArgument = q11EdgeS001G022082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G022082P08LogArgument q11EdgeS001G022082P08LogK q11EdgeS001G022082P08LogPositive q11EdgeS001G022082P08LogValue q11EdgeS001G022082P08LogK_exact q11EdgeS001G022082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P08LogArgument = N3.frac (131043695872283916581034961352758213521761) (98106273373292528301859394396694025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (98106273373292528301859394396694025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98106273373292528301859394396694024999999 rfl
  have hInt7 : (0 : Int) * 98106273373292528301859394396694025000000 < (131043695872283916581034961352758213521761 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131043695872283916581034961352758213521760 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G022082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P08LogPositive.lo = N3.frac (9946440195) (34359738368) := rfl
  have hBridge10 : q11EdgeS001G022082P08LogPositive.hi = N3.frac (159143044895) (549755813888) := rfl
  have hBridge11 : q11EdgeS001G022082P08LogValue.lo = N3.frac (9946440195) (34359738368) := rfl
  have hBridge12 : q11EdgeS001G022082P08LogValue.hi = N3.frac (159143044895) (549755813888) := rfl
  have hInt13 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9946440195 : Int) * 34359738368 = (9946440195 : Int) * 34359738368 := rfl
  have hBridge16 : q11EdgeS001G022082P08LogPositive.lo = q11EdgeS001G022082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (159143044895 : Int) * 549755813888 = (159143044895 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS001G022082P08LogPositive.hi = q11EdgeS001G022082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G022082P08AtanMagnitude : Rat := ((360367962470324628431 : Rat) / 34331144712500000000)
def q11EdgeS001G022082P08AtanReduced : Rat := ((34331144712500000000 : Rat) / 360367962470324628431)
def q11EdgeS001G022082P08AtanRatio : Rat := ((34331144712500000000 : Rat) / 360367962470324628431)
def q11EdgeS001G022082P08AtanDown : Rat := ((13093385351 : Rat) / 137438953472)
def q11EdgeS001G022082P08AtanUp : Rat := ((104747082809 : Rat) / 1099511627776)
def q11EdgeS001G022082P08AtanIndex : Nat := 0
theorem q11EdgeS001G022082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G022082P08AtanArgument = q11EdgeS001G022082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G022082P08AtanArgument = N3.frac (360367962470324628431) (34331144712500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (0 : Int) * 34331144712500000000 ≤ (360367962470324628431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360367962470324628431 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G022082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G022082P08AtanMagnitude = N3.frac (360367962470324628431) (34331144712500000000) := rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360367962470324628431 : Int) * 34331144712500000000 = (360367962470324628431 : Int) * 34331144712500000000 := rfl
  have hBridge11 : q11EdgeS001G022082P08AtanArgument = q11EdgeS001G022082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G022082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G022082P08AtanMagnitude = q11EdgeS001G022082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G022082P08AtanMagnitude = N3.frac (360367962470324628431) (34331144712500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt5 : (1 : Int) * 34331144712500000000 < (360367962470324628431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326036817757824628430 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (34331144712500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 34331144712500000000 * (360367962470324628431 : Int) = (34331144712500000000 : Int) * 1 * (360367962470324628431 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G022082P08AtanMagnitude) = N3.frac (34331144712500000000) (360367962470324628431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G022082P08AtanReduced = N3.frac (34331144712500000000) (360367962470324628431) := rfl
  have hInt14 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (34331144712500000000 : Int) * 360367962470324628431 = (34331144712500000000 : Int) * 360367962470324628431 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G022082P08AtanMagnitude) = q11EdgeS001G022082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G022082P08AtanIndex_exact : atIdx q11EdgeS001G022082P08AtanReduced = q11EdgeS001G022082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G022082P08AtanReduced = N3.frac (34331144712500000000) (360367962470324628431) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (360367962470324628431 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 360367962470324628430 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (34331144712500000000 : Int) * 8 < (1 : Int) * 360367962470324628431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 85718804770324628430 rfl
  have hBridge13 : q11EdgeS001G022082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G022082P08AtanIndex]
theorem q11EdgeS001G022082P08AtanRatio_exact : (q11EdgeS001G022082P08AtanReduced - (q11EdgeS001G022082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G022082P08AtanReduced * ((q11EdgeS001G022082P08AtanIndex : Rat) / 4)) = q11EdgeS001G022082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G022082P08AtanReduced = N3.frac (34331144712500000000) (360367962470324628431) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G022082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G022082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G022082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((34331144712500000000 : Int) * 1 - (0 : Int) * 360367962470324628431) * (360367962470324628431 : Int) = (34331144712500000000 : Int) * 360367962470324628431 * 1 := rfl
  have hBridge16 : (q11EdgeS001G022082P08AtanReduced - ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (34331144712500000000) (360367962470324628431) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (34331144712500000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 360367962470324628431 * 1 := rfl
  have hBridge22 : (q11EdgeS001G022082P08AtanReduced * ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G022082P08AtanReduced * ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (34331144712500000000 : Int) * 1 * (360367962470324628431 : Int) = (34331144712500000000 : Int) * 360367962470324628431 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P08AtanReduced - ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P08AtanReduced * ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (34331144712500000000) (360367962470324628431) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G022082P08AtanRatio = N3.frac (34331144712500000000) (360367962470324628431) := rfl
  have hInt35 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (360367962470324628431 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (34331144712500000000 : Int) * 360367962470324628431 = (34331144712500000000 : Int) * 360367962470324628431 := rfl
  have hBridge38 : ((q11EdgeS001G022082P08AtanReduced - ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G022082P08AtanReduced * ((q11EdgeS001G022082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G022082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G022082P08AtanDown_exact : rdn q11EdgeS001G022082P08AtanRatio = q11EdgeS001G022082P08AtanDown := by
  have hBridge1 : q11EdgeS001G022082P08AtanRatio = N3.frac (34331144712500000000) (360367962470324628431) := rfl
  have hInt2 : 0 < (360367962470324628431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (104747082808 : Int) * 360367962470324628431 ≤ (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 24960437496211885752 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 < ((104747082808 : Int)+1) * 360367962470324628431 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 335407524974112742678 rfl
  have hBridge5 : (rdn q11EdgeS001G022082P08AtanRatio) = N3.frac (104747082808) 1099511627776 := root129_rdn_cert (104747082808 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104747082808 : Int) * 137438953472 = (13093385351 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G022082P08AtanRatio) = q11EdgeS001G022082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G022082P08AtanUp_exact : rup q11EdgeS001G022082P08AtanRatio = q11EdgeS001G022082P08AtanUp := by
  have hBridge1 : q11EdgeS001G022082P08AtanRatio = N3.frac (34331144712500000000) (360367962470324628431) := rfl
  have hInt2 : 0 < (360367962470324628431 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((104747082809 : Int)-1) * 360367962470324628431 < (34331144712500000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24960437496211885751 rfl
  have hInt4 : (34331144712500000000 : Int) * 1099511627776 ≤ (104747082809 : Int) * 360367962470324628431 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 335407524974112742679 rfl
  have hBridge5 : (rup q11EdgeS001G022082P08AtanRatio) = N3.frac (104747082809) 1099511627776 := root129_rup_cert (104747082809 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G022082P08AtanUp = N3.frac (104747082809) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (104747082809 : Int) * 1099511627776 = (104747082809 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G022082P08AtanRatio) = q11EdgeS001G022082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G022082P08AtanH0 : Rat := ((8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS001G022082P08AtanH1 : Rat := ((146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS001G022082P08AtanH2 : Rat := ((4640743431022831500795265543399735797037098520952865702880630567171477 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS001G022082P08AtanH3 : Rat := ((35076879168169440977711658763170504457405526239 : Rat) / (693 * 2 ^ 148))
def q11EdgeS001G022082P08AtanH4 : Rat := ((206241194586716356863815 : Rat) / (99 * 2 ^ 74))
def q11EdgeS001G022082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G022082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G022082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G022082P08AtanP1 : Rat := ((171436739949781393201 : Rat) / (1 * 2 ^ 74))
def q11EdgeS001G022082P08AtanP2 : Rat := ((29390555804608971528597117948832569026401 : Rat) / (1 * 2 ^ 148))
def q11EdgeS001G022082P08AtanP3 : Rat := ((5038621072454286288059781661400937789354113187718141930899601 : Rat) / (1 * 2 ^ 222))
def q11EdgeS001G022082P08AtanP4 : Rat := ((863804770503834109804932400140109183689991220159971793143375017074018309035012801 : Rat) / (1 * 2 ^ 296))
def q11EdgeS001G022082P08AtanP5 : Rat := ((148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001 : Rat) / (1 * 2 ^ 370))
def q11EdgeS001G022082P08AtanP6 : Rat := ((25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS001G022082P08AtanH6_exact : hsum (-q11EdgeS001G022082P08AtanDown ^ 2) 6 0 = q11EdgeS001G022082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge8 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (-171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G022082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G022082P08AtanH5_exact : hsum (-q11EdgeS001G022082P08AtanDown ^ 2) 5 1 = q11EdgeS001G022082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge8 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (-171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-171436739949781393201 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH6)) = q11EdgeS001G022082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P08AtanDown ^ 2) 5 0 q11EdgeS001G022082P08AtanH6 q11EdgeS001G022082P08AtanH5 q11EdgeS001G022082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_5f59119af63f6377 : q11EdgeS001G022082P08AtanH4 = N3.frac (206241194586716356863815) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanH4_exact : hsum (-q11EdgeS001G022082P08AtanDown ^ 2) 4 2 = q11EdgeS001G022082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge8 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (-171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P08AtanH4 = N3.frac (206241194586716356863815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5f59119af63f6377
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-171436739949781393201 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-171436739949781393201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH5) = N3.frac (-171436739949781393201) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-171436739949781393201 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (206241194586716356863815 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH5)) = N3.frac (206241194586716356863815) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (206241194586716356863815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (206241194586716356863815 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH5)) = q11EdgeS001G022082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P08AtanDown ^ 2) 4 1 q11EdgeS001G022082P08AtanH5 q11EdgeS001G022082P08AtanH4 q11EdgeS001G022082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2a5ebc8e677fbd87 : q11EdgeS001G022082P08AtanH3 = N3.frac (35076879168169440977711658763170504457405526239) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanH3_exact : hsum (-q11EdgeS001G022082P08AtanDown ^ 2) 3 3 = q11EdgeS001G022082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge8 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (-171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P08AtanH3 = N3.frac (35076879168169440977711658763170504457405526239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a5ebc8e677fbd87
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P08AtanH4 = N3.frac (206241194586716356863815) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_5f59119af63f6377
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-171436739949781393201 : Int) * (206241194586716356863815 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-35357318043295154068702711529214309723921815 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH4) = N3.frac (-35357318043295154068702711529214309723921815) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-35357318043295154068702711529214309723921815 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35076879168169440977711658763170504457405526239 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH4)) = N3.frac (35076879168169440977711658763170504457405526239) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35076879168169440977711658763170504457405526239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35076879168169440977711658763170504457405526239 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH4)) = q11EdgeS001G022082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P08AtanDown ^ 2) 3 2 q11EdgeS001G022082P08AtanH4 q11EdgeS001G022082P08AtanH3 q11EdgeS001G022082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_265eb3940fb39563 : q11EdgeS001G022082P08AtanH2 = N3.frac (4640743431022831500795265543399735797037098520952865702880630567171477) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanH2_exact : hsum (-q11EdgeS001G022082P08AtanDown ^ 2) 2 4 = q11EdgeS001G022082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge8 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (-171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P08AtanH2 = N3.frac (4640743431022831500795265543399735797037098520952865702880630567171477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_265eb3940fb39563
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P08AtanH3 = N3.frac (35076879168169440977711658763170504457405526239) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_2a5ebc8e677fbd87
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-171436739949781393201 : Int) * (35076879168169440977711658763170504457405526239 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-6013465812203368726158964085283043434107350050457695894113981701039 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH3) = N3.frac (-6013465812203368726158964085283043434107350050457695894113981701039) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-6013465812203368726158964085283043434107350050457695894113981701039 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4640743431022831500795265543399735797037098520952865702880630567171477 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH3)) = N3.frac (4640743431022831500795265543399735797037098520952865702880630567171477) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4640743431022831500795265543399735797037098520952865702880630567171477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4640743431022831500795265543399735797037098520952865702880630567171477 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH3)) = q11EdgeS001G022082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P08AtanDown ^ 2) 2 3 q11EdgeS001G022082P08AtanH3 q11EdgeS001G022082P08AtanH2 q11EdgeS001G022082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_b7f5fa5188fa4701 : q11EdgeS001G022082P08AtanH1 = N3.frac (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanH1_exact : hsum (-q11EdgeS001G022082P08AtanDown ^ 2) 1 5 = q11EdgeS001G022082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge8 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (-171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P08AtanH1 = N3.frac (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b7f5fa5188fa4701
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P08AtanH2 = N3.frac (4640743431022831500795265543399735797037098520952865702880630567171477) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_265eb3940fb39563
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-171436739949781393201 : Int) * (4640743431022831500795265543399735797037098520952865702880630567171477 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-795593924757917428448069978664710725780557427819090069920107488035013889779015238928927877 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH2) = N3.frac (-795593924757917428448069978664710725780557427819090069920107488035013889779015238928927877) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-795593924757917428448069978664710725780557427819090069920107488035013889779015238928927877 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH2)) = N3.frac (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH2)) = q11EdgeS001G022082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P08AtanDown ^ 2) 1 4 q11EdgeS001G022082P08AtanH2 q11EdgeS001G022082P08AtanH1 q11EdgeS001G022082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_be523e0112cbfdac : q11EdgeS001G022082P08AtanH0 = N3.frac (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanH0_exact : hsum (-q11EdgeS001G022082P08AtanDown ^ 2) 0 6 = q11EdgeS001G022082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt2 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge8 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (-171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G022082P08AtanH0 = N3.frac (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_be523e0112cbfdac
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G022082P08AtanH1 = N3.frac (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_b7f5fa5188fa4701
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-171436739949781393201 : Int) * (146252940616887796924055353153387275275122317239940683022876281199734386186886853238685070203 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-25073127347428213932405092551334936986128532856849886294712934973396433346188095744939722509577512983683831889803 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH1) = N3.frac (-25073127347428213932405092551334936986128532856849886294712934973396433346188095744939722509577512983683831889803) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-25073127347428213932405092551334936986128532856849886294712934973396433346188095744939722509577512983683831889803 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH1)) = N3.frac (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G022082P08AtanDown ^ 2)) * q11EdgeS001G022082P08AtanH1)) = q11EdgeS001G022082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G022082P08AtanDown ^ 2) 0 5 q11EdgeS001G022082P08AtanH1 q11EdgeS001G022082P08AtanH0 q11EdgeS001G022082P08AtanH1_exact hBridge33
theorem q11EdgeS001G022082P08AtanP0_exact : (q11EdgeS001G022082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G022082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G022082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_4d4eaf995fa2e02c : q11EdgeS001G022082P08AtanP1 = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanP1_exact : (q11EdgeS001G022082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G022082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G022082P08AtanP1 = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4d4eaf995fa2e02c
  have hBridge2 : q11EdgeS001G022082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge10 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (171436739949781393201 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08AtanP0 * (q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (171436739949781393201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (171436739949781393201 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P08AtanP0 * (q11EdgeS001G022082P08AtanDown ^ 2)) = q11EdgeS001G022082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08AtanDown ^ 2) 0 q11EdgeS001G022082P08AtanP0 q11EdgeS001G022082P08AtanP1 q11EdgeS001G022082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_5241c78a169d3c9e : q11EdgeS001G022082P08AtanP2 = N3.frac (29390555804608971528597117948832569026401) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanP2_exact : (q11EdgeS001G022082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G022082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G022082P08AtanP2 = N3.frac (29390555804608971528597117948832569026401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5241c78a169d3c9e
  have hBridge2 : q11EdgeS001G022082P08AtanP1 = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_4d4eaf995fa2e02c
  have hBridge3 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge10 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (171436739949781393201 : Int) * (171436739949781393201 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (29390555804608971528597117948832569026401 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08AtanP1 * (q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (29390555804608971528597117948832569026401) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (29390555804608971528597117948832569026401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (29390555804608971528597117948832569026401 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P08AtanP1 * (q11EdgeS001G022082P08AtanDown ^ 2)) = q11EdgeS001G022082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08AtanDown ^ 2) 1 q11EdgeS001G022082P08AtanP1 q11EdgeS001G022082P08AtanP2 q11EdgeS001G022082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_3036030151227516 : q11EdgeS001G022082P08AtanP3 = N3.frac (5038621072454286288059781661400937789354113187718141930899601) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanP3_exact : (q11EdgeS001G022082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G022082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G022082P08AtanP3 = N3.frac (5038621072454286288059781661400937789354113187718141930899601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3036030151227516
  have hBridge2 : q11EdgeS001G022082P08AtanP2 = N3.frac (29390555804608971528597117948832569026401) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_5241c78a169d3c9e
  have hBridge3 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge10 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (29390555804608971528597117948832569026401 : Int) * (171436739949781393201 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (5038621072454286288059781661400937789354113187718141930899601 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08AtanP2 * (q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (5038621072454286288059781661400937789354113187718141930899601) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5038621072454286288059781661400937789354113187718141930899601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (5038621072454286288059781661400937789354113187718141930899601 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P08AtanP2 * (q11EdgeS001G022082P08AtanDown ^ 2)) = q11EdgeS001G022082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08AtanDown ^ 2) 2 q11EdgeS001G022082P08AtanP2 q11EdgeS001G022082P08AtanP3 q11EdgeS001G022082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a252743a3bd9d66e : q11EdgeS001G022082P08AtanP4 = N3.frac (863804770503834109804932400140109183689991220159971793143375017074018309035012801) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanP4_exact : (q11EdgeS001G022082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G022082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G022082P08AtanP4 = N3.frac (863804770503834109804932400140109183689991220159971793143375017074018309035012801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a252743a3bd9d66e
  have hBridge2 : q11EdgeS001G022082P08AtanP3 = N3.frac (5038621072454286288059781661400937789354113187718141930899601) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_3036030151227516
  have hBridge3 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge10 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5038621072454286288059781661400937789354113187718141930899601 : Int) * (171436739949781393201 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (863804770503834109804932400140109183689991220159971793143375017074018309035012801 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08AtanP3 * (q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (863804770503834109804932400140109183689991220159971793143375017074018309035012801) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (863804770503834109804932400140109183689991220159971793143375017074018309035012801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (863804770503834109804932400140109183689991220159971793143375017074018309035012801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P08AtanP3 * (q11EdgeS001G022082P08AtanDown ^ 2)) = q11EdgeS001G022082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08AtanDown ^ 2) 3 q11EdgeS001G022082P08AtanP3 q11EdgeS001G022082P08AtanP4 q11EdgeS001G022082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5e3d7234c89d25fc : q11EdgeS001G022082P08AtanP5 = N3.frac (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanP5_exact : (q11EdgeS001G022082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G022082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G022082P08AtanP5 = N3.frac (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5e3d7234c89d25fc
  have hBridge2 : q11EdgeS001G022082P08AtanP4 = N3.frac (863804770503834109804932400140109183689991220159971793143375017074018309035012801) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a252743a3bd9d66e
  have hBridge3 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge10 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (863804770503834109804932400140109183689991220159971793143375017074018309035012801 : Int) * (171436739949781393201 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08AtanP4 * (q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P08AtanP4 * (q11EdgeS001G022082P08AtanDown ^ 2)) = q11EdgeS001G022082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08AtanDown ^ 2) 4 q11EdgeS001G022082P08AtanP4 q11EdgeS001G022082P08AtanP5 q11EdgeS001G022082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_913b1383c59764c4 : q11EdgeS001G022082P08AtanP6 = N3.frac (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanP6_exact : (q11EdgeS001G022082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G022082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G022082P08AtanP6 = N3.frac (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_913b1383c59764c4
  have hBridge2 : q11EdgeS001G022082P08AtanP5 = N3.frac (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_5e3d7234c89d25fc
  have hBridge3 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hInt4 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (13093385351 : Int) * (13093385351 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (171436739949781393201 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G022082P08AtanDown ^ 2) = (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanDown) := pow_two q11EdgeS001G022082P08AtanDown
  have hBridge10 : (q11EdgeS001G022082P08AtanDown ^ 2) = N3.frac (171436739949781393201) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (148087873808246405164727168318177770902461789808191309711478700165815923387035103521352563022649366001 : Int) * (171436739949781393201 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G022082P08AtanP5 * (q11EdgeS001G022082P08AtanDown ^ 2)) = N3.frac (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G022082P08AtanP5 * (q11EdgeS001G022082P08AtanDown ^ 2)) = q11EdgeS001G022082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G022082P08AtanDown ^ 2) 5 q11EdgeS001G022082P08AtanP5 q11EdgeS001G022082P08AtanP6 q11EdgeS001G022082P08AtanP5_exact hBridge19
def q11EdgeS001G022082P08AtanSeries : QI := ⟨((26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Rat) / (45045 * 2 ^ 481)), ((26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G022082P08AtanShifted : QI := ⟨((26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Rat) / (45045 * 2 ^ 481)), ((26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS001G022082P08AtanPositive : QI := ⟨((7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389 : Rat) / (859165191650390625 * 2 ^ 481)), ((7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923 : Rat) / (859165191650390625 * 2 ^ 481))⟩
def q11EdgeS001G022082P08AtanValue : QI := ⟨((811338458113 : Rat) / 549755813888), ((405669229057 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_d281c3ece8ae0dac : q11EdgeS001G022082P08AtanSeries.lo = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a5873529705e4842 : q11EdgeS001G022082P08AtanSeries.hi = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanSeries_exact : atser q11EdgeS001G022082P08AtanRatio = q11EdgeS001G022082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G022082P08AtanRatio q11EdgeS001G022082P08AtanDown q11EdgeS001G022082P08AtanUp q11EdgeS001G022082P08AtanH0 q11EdgeS001G022082P08AtanP6 q11EdgeS001G022082P08AtanSeries
    q11EdgeS001G022082P08AtanDown_exact q11EdgeS001G022082P08AtanUp_exact q11EdgeS001G022082P08AtanH0_exact q11EdgeS001G022082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P08AtanDown = N3.frac (13093385351) (137438953472) := rfl
  have hBridge5 : q11EdgeS001G022082P08AtanUp = N3.frac (104747082809) (1099511627776) := rfl
  have hBridge6 : q11EdgeS001G022082P08AtanH0 = N3.frac (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_be523e0112cbfdac
  have hBridge7 : q11EdgeS001G022082P08AtanP6 = N3.frac (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_913b1383c59764c4
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (137438953472 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 137438953471 rfl
  have hInt10 : (0 : Int) * 137438953472 ≤ (13093385351 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 13093385351 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G022082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (13093385351 : Int) * (8307931723147375891935934381752719130067173259877694346154068598578326341204460999015218515599323408366106572554357 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (108778951520966039117564522264538294362038990006861519203589204977674557542023917340356687538212146100612170641988036595024307 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanH0) = N3.frac (108778951520966039117564522264538294362038990006861519203589204977674557542023917340356687538212146100612170641988036595024307) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (13093385351 : Int) * (25387702311780382111683731781227003294101647618148511429766903924095362365072330455676579637098488807192981297549141959201 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (332410969544614089870302219649330781736619257628429761296966045184374633517874765643786882614170249492338044751346907531221813064551 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanP6) = N3.frac (332410969544614089870302219649330781736619257628429761296966045184374633517874765643786882614170249492338044751346907531221813064551) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (332410969544614089870302219649330781736619257628429761296966045184374633517874765643786882614170249492338044751346907531221813064551 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (332410969544614089870302219649330781736619257628429761296966045184374633517874765643786882614170249492338044751346907531221813064551 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanP6) / (13 : Rat)) = N3.frac (332410969544614089870302219649330781736619257628429761296966045184374633517874765643786882614170249492338044751346907531221813064551) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((108778951520966039117564522264538294362038990006861519203589204977674557542023917340356687538212146100612170641988036595024307 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (332410969544614089870302219649330781736619257628429761296966045184374633517874765643786882614170249492338044751346907531221813064551 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanH0) - ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanP6) / (13 : Rat))) = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((108778951520966039117564522264538294362038990006861519203589204977674557542023917340356687538212146100612170641988036595024307 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (332410969544614089870302219649330781736619257628429761296966045184374633517874765643786882614170249492338044751346907531221813064551 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (26712091884625377776378046509633277179283947761455617349114047192122380385495978600152300989104434272940412146601286197341582962280330178491392720159 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanH0) + ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanP6) / (13 : Rat))) = N3.frac (26712091884625377776378046509633277179283947761455617349114047192122380385495978600152300989104434272940412146601286197341582962280330178491392720159) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((104747082809 : Int) * 137438953472 - (13093385351 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := rfl
  have hBridge43 : (q11EdgeS001G022082P08AtanUp - q11EdgeS001G022082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((26712091884625377776378046509633277179283947761455617349114047192122380385495978600152300989104434272940412146601286197341582962280330178491392720159 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanH0) + ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P08AtanUp - q11EdgeS001G022082P08AtanDown)) = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G022082P08AtanSeries.lo = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d281c3ece8ae0dac
  have hBridge52 : q11EdgeS001G022082P08AtanSeries.hi = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a5873529705e4842
  have hInt53 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanH0) - ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanP6) / (13 : Rat))) = q11EdgeS001G022082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanH0) + ((q11EdgeS001G022082P08AtanDown * q11EdgeS001G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G022082P08AtanUp - q11EdgeS001G022082P08AtanDown)) = q11EdgeS001G022082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_bb235b442365f5e5 : q11EdgeS001G022082P08AtanShifted.lo = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_5b10c572baec2669 : q11EdgeS001G022082P08AtanShifted.hi = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanShifted_exact : atanS q11EdgeS001G022082P08AtanReduced = q11EdgeS001G022082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G022082P08AtanReduced q11EdgeS001G022082P08AtanRatio q11EdgeS001G022082P08AtanIndex q11EdgeS001G022082P08AtanSeries q11EdgeS001G022082P08AtanShifted
    q11EdgeS001G022082P08AtanIndex_exact q11EdgeS001G022082P08AtanRatio_exact q11EdgeS001G022082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P08AtanSeries.lo = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_d281c3ece8ae0dac
  have hBridge5 : q11EdgeS001G022082P08AtanSeries.hi = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_a5873529705e4842
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G022082P08AtanSeries.lo) = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * 1) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * 1 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G022082P08AtanSeries.hi) = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G022082P08AtanShifted.lo = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bb235b442365f5e5
  have hBridge17 : q11EdgeS001G022082P08AtanShifted.hi = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b10c572baec2669
  have hInt18 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G022082P08AtanSeries.lo) = q11EdgeS001G022082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G022082P08AtanSeries.hi) = q11EdgeS001G022082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G022082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_f367d98093087705 : q11EdgeS001G022082P08AtanPositive.lo = N3.frac (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8953dabc3822072d : q11EdgeS001G022082P08AtanPositive.hi = N3.frac (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS001G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G022082P08AtanPositive_exact : atanP q11EdgeS001G022082P08AtanMagnitude = q11EdgeS001G022082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G022082P08AtanMagnitude q11EdgeS001G022082P08AtanReduced q11EdgeS001G022082P08AtanShifted q11EdgeS001G022082P08AtanPositive
    q11EdgeS001G022082P08AtanReduced_exact q11EdgeS001G022082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P08AtanMagnitude = N3.frac (360367962470324628431) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (1 : Int) * 34331144712500000000 < (360367962470324628431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 326036817757824628430 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G022082P08AtanShifted.lo = N3.frac (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bb235b442365f5e5
  have hBridge24 : q11EdgeS001G022082P08AtanShifted.hi = N3.frac (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_5b10c572baec2669
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (26712091884881162544627230981389482577145784982158428092021549082945659495043571543379394812981217678248236207622259226917788118413268195134837619999 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389 : Int) * 100000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P08AtanShifted.hi) = N3.frac (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) - (26712091884623074168359102333990475984901777899138182577658682173876592410802850883942022116978522829843895946772304294691456128211138811326855381729 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) = (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923 : Int) * 200000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P08AtanShifted.lo) = N3.frac (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G022082P08AtanPositive.lo = N3.frac (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f367d98093087705
  have hBridge46 : q11EdgeS001G022082P08AtanPositive.hi = N3.frac (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8953dabc3822072d
  have hInt47 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G022082P08AtanShifted.hi) = q11EdgeS001G022082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) = (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G022082P08AtanShifted.lo) = q11EdgeS001G022082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G022082P08AtanValue_exact : atanI q11EdgeS001G022082P08AtanArgument = q11EdgeS001G022082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G022082P08AtanArgument q11EdgeS001G022082P08AtanMagnitude q11EdgeS001G022082P08AtanPositive q11EdgeS001G022082P08AtanValue
    q11EdgeS001G022082P08AtanMagnitude_exact q11EdgeS001G022082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P08AtanArgument = N3.frac (360367962470324628431) (34331144712500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (34331144712500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 34331144712499999999 rfl
  have hInt7 : (0 : Int) * 34331144712500000000 ≤ (360367962470324628431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360367962470324628431 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G022082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G022082P08AtanPositive.lo = N3.frac (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_f367d98093087705
  have hBridge10 : q11EdgeS001G022082P08AtanPositive.hi = N3.frac (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923) (((859165191650390625 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_8953dabc3822072d
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1622676916226 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) ≤ (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 4617928511933428502244632675582691259368619836125682101809949625569386028517129477834458335993048774838308749468899069018366035763888956337912377393967892858404864 rfl
  have hInt13 : (7916565684516695704643358643875517574193062276120813753782132310921106459009374247716578368610155916422567570231209971044882653862102066289669309250607101764575389 : Int) * 1099511627776 < ((1622676916226 : Int)+1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 746266871099708630880063949784785251344789714973851951628264685890150332228733191473982384088089677344247559749078886926666239034448629554644422606032107141595135 rfl
  have hBridge14 : (rdn q11EdgeS001G022082P08AtanPositive.lo) = N3.frac (1622676916226) 1099511627776 := root129_rdn_cert (1622676916226 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1622676916228 : Int)-1) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) < (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 4666238703064852647157492886541080149075790256717026882053827741060779726753386422010165748063880451639869852306425109542282855804365304191307483411404597911093247 rfl
  have hInt17 : (7916565684521618349786377753256026860937558575009603450986480358986911957879179162418052012785762801798306327268847774897636789591429592326718350596484470846381923 : Int) * 1099511627776 ≤ (1622676916228 : Int) * ((859165191650390625 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 697956679968284485967203738826396361637619294382507171384386570398756633992476247298274972017258000542686456911552846402749418993972281701249316588595402088906752 rfl
  have hBridge18 : (rup q11EdgeS001G022082P08AtanPositive.hi) = N3.frac (1622676916228) 1099511627776 := root129_rup_cert (1622676916228 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G022082P08AtanValue.lo = N3.frac (811338458113) (549755813888) := rfl
  have hBridge20 : q11EdgeS001G022082P08AtanValue.hi = N3.frac (405669229057) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1622676916226 : Int) * 549755813888 = (811338458113 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G022082P08AtanPositive.lo) = q11EdgeS001G022082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1622676916228 : Int) * 274877906944 = (405669229057 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G022082P08AtanPositive.hi) = q11EdgeS001G022082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G022082P08 : EV := ⟨⟨((-904064456943 : Rat) / 1099511627776), ((-226016113725 : Rat) / 274877906944)⟩, ⟨((9946440195 : Rat) / 68719476736), ((159143044895 : Rat) / 1099511627776)⟩, ⟨((811338458113 : Rat) / 549755813888), ((405669229057 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS001G022082P08AtU_exact : edge q11EdgeS001G022082P08U q11EdgeS001G022082Y = q11EdgeS001G022082P08 := by
  refine q11Edge082_exact q11EdgeS001G022082P08U q11EdgeS001G022082Y q11EdgeS001G022082P08LogArgument q11EdgeS001G022082P08AtanArgument q11EdgeS001G022082P08LogValue q11EdgeS001G022082P08AtanValue q11EdgeS001G022082P08
    q11EdgeS001G022082P08LogArgument_exact q11EdgeS001G022082P08AtanArgument_exact q11EdgeS001G022082P08LogValue_exact q11EdgeS001G022082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G022082P08U = N3.frac (360367962470324628431) (313219209776942845000) := rfl
  have hBridge5 : q11EdgeS001G022082Y = N3.frac (6866228942500000) (62643841955388569) := rfl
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
  have hInt17 : 0 < (313219209776942845000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 313219209776942844999 rfl
  have hInt18 : (0 : Int) * 313219209776942845000 ≤ (360367962470324628431 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 360367962470324628431 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G022082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (62643841955388569 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 62643841955388568 rfl
  have hInt22 : (0 : Int) * 62643841955388569 ≤ (6866228942500000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6866228942500000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G022082P08LogValue.lo = N3.frac (9946440195) (34359738368) := rfl
  have hBridge25 : q11EdgeS001G022082P08LogValue.hi = N3.frac (159143044895) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (9946440195 : Int) * (68719476736 : Int) = (9946440195 : Int) * 2 * 34359738368 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.lo) = N3.frac (9946440195) (68719476736) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (159143044895 : Int) * (1099511627776 : Int) = (159143044895 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.hi) = N3.frac (159143044895) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G022082P08AtanValue.lo = N3.frac (811338458113) (549755813888) := rfl
  have hBridge37 : q11EdgeS001G022082P08AtanValue.hi = N3.frac (405669229057) (274877906944) := rfl
  have hInt38 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((9946440195 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-58773036541 : Int) * 68719476736 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.lo) - (1 : Rat)) = N3.frac (-58773036541) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (21524260199534927586179153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (360367962470324628431 : Int) * (-58773036541 : Int) * (21524260199534927586179153920000 : Int) = (-21179919426474106014907410497171 : Int) * 313219209776942845000 * 68719476736 := rfl
  have hBridge47 : (q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.lo) - (1 : Rat))) = N3.frac (-21179919426474106014907410497171) (21524260199534927586179153920000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (6866228942500000 : Int) * (811338458113 : Int) * (1076213009976746379308957696 : Int) = (174088612601837641734453125 : Int) * 62643841955388569 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.lo) = N3.frac (174088612601837641734453125) (1076213009976746379308957696) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (21524260199534927586179153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1076213009976746379308957696 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (21524260199534927586179153920000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-21179919426474106014907410497171 : Int) * 1076213009976746379308957696 + (174088612601837641734453125 : Int) * 21524260199534927586179153920000) * (21524260199534927586179153920000 : Int) = (-17698147174437353180218347997171 : Int) * 21524260199534927586179153920000 * 1076213009976746379308957696 := rfl
  have hBridge57 : ((q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.lo)) = N3.frac (-17698147174437353180218347997171) (21524260199534927586179153920000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((159143044895 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-940368582881 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.hi) - (1 : Rat)) = N3.frac (-940368582881) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (313219209776942845000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (360367962470324628431 : Int) * (-940368582881 : Int) * (344388163192558841378866462720000 : Int) = (-338878710183932562853692352489711 : Int) * 313219209776942845000 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.hi) - (1 : Rat))) = N3.frac (-338878710183932562853692352489711) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (62643841955388569 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (538106504988373189654478848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (6866228942500000 : Int) * (405669229057 : Int) * (538106504988373189654478848 : Int) = (87044306301026105694453125 : Int) * 62643841955388569 * 274877906944 := rfl
  have hBridge72 : (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.hi) = N3.frac (87044306301026105694453125) (538106504988373189654478848) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (538106504988373189654478848 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (344388163192558841378866462720000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-338878710183932562853692352489711 : Int) * 538106504988373189654478848 + (87044306301026105694453125 : Int) * 344388163192558841378866462720000) * (344388163192558841378866462720000 : Int) = (-283170354151275855209242352489711 : Int) * 344388163192558841378866462720000 * 538106504988373189654478848 := rfl
  have hBridge77 : ((q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.hi)) = N3.frac (-283170354151275855209242352489711) (344388163192558841378866462720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (21524260199534927586179153920000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-904064456943 : Int) * 21524260199534927586179153920000 ≤ (-17698147174437353180218347997171 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 7543917241000531520894013538304 rfl
  have hInt80 : (-17698147174437353180218347997171 : Int) * 1099511627776 < ((-904064456943 : Int)+1) * 21524260199534927586179153920000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 13980342958534396065285140381695 rfl
  have hBridge81 : (rdn ((q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.lo))) = N3.frac (-904064456943) 1099511627776 := root129_rdn_cert (-904064456943 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (344388163192558841378866462720000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-904064454900 : Int)-1) * 344388163192558841378866462720000 < (-283170354151275855209242352489711 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 261626322232483774585129888907263 rfl
  have hInt84 : (-283170354151275855209242352489711 : Int) * 1099511627776 ≤ (-904064454900 : Int) * 344388163192558841378866462720000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 82761840960075066793736573812736 rfl
  have hBridge85 : (rup ((q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.hi))) = N3.frac (-904064454900) 1099511627776 := root129_rup_cert (-904064454900 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G022082P08.g.lo = N3.frac (-904064456943) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-904064456943 : Int) * 1099511627776 = (-904064456943 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.lo))) = q11EdgeS001G022082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G022082P08.g.hi = N3.frac (-226016113725) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-904064454900 : Int) * 274877906944 = (-226016113725 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G022082Y * q11EdgeS001G022082P08AtanValue.hi))) = q11EdgeS001G022082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G022082P08.l.lo = N3.frac (9946440195) (68719476736) := rfl
  have hInt97 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (68719476736 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (9946440195 : Int) * 68719476736 = (9946440195 : Int) * 68719476736 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.lo) = q11EdgeS001G022082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G022082P08.l.hi = N3.frac (159143044895) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (159143044895 : Int) * 1099511627776 = (159143044895 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G022082P08LogValue.hi) = q11EdgeS001G022082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G022082P08.a.lo = N3.frac (811338458113) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (811338458113 : Int) * 549755813888 = (811338458113 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS001G022082P08AtanValue.lo = q11EdgeS001G022082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G022082P08.a.hi = N3.frac (405669229057) (274877906944) := rfl
  have hInt112 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (405669229057 : Int) * 274877906944 = (405669229057 : Int) * 274877906944 := rfl
  have hBridge115 : q11EdgeS001G022082P08AtanValue.hi = q11EdgeS001G022082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G022082P08_exact : edge (q11EdgeS001G022082X - pinnedEdge 8) q11EdgeS001G022082Y = q11EdgeS001G022082P08 := by
  rw [q11EdgeS001G022082P08U_exact]
  exact q11EdgeS001G022082P08AtU_exact

end Li2Lean.P0.Q11Data
end
