/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S001G030.Coordinates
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
def q11EdgeS001G030082P08U : Rat := ((230459600710396113311 : Rat) / 200585915790318445000)
def q11EdgeS001G030082P08LogArgument : Rat := ((53726147758797000219978109007375151382721 : Rat) / 40234709613440722488007594507218025000000)
def q11EdgeS001G030082P08AtanArgument : Rat := ((230459600710396113311 : Rat) / 24789517930000000000)
theorem q11EdgeS001G030082P08U_exact : q11EdgeS001G030082X - pinnedEdge 8 = q11EdgeS001G030082P08U := by
  have hBridge1 : q11EdgeS001G030082X = N3.frac (481191995448294169561) (200585915790318445000) := rfl
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((481191995448294169561 : Int) * 32 - (40 : Int) * 200585915790318445000) * (200585915790318445000 : Int) = (230459600710396113311 : Int) * 200585915790318445000 * 32 := rfl
  have hBridge7 : (q11EdgeS001G030082X - pinnedEdge 8) = N3.frac (230459600710396113311) (200585915790318445000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS001G030082P08U = N3.frac (230459600710396113311) (200585915790318445000) := rfl
  have hInt9 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (230459600710396113311 : Int) * 200585915790318445000 = (230459600710396113311 : Int) * 200585915790318445000 := rfl
  have hBridge12 : (q11EdgeS001G030082X - pinnedEdge 8) = q11EdgeS001G030082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS001G030082P08LogArgument_exact : q11EdgeS001G030082P08U ^ 2 + q11EdgeS001G030082Y ^ 2 = q11EdgeS001G030082P08LogArgument := by
  have hBridge1 : q11EdgeS001G030082P08U = N3.frac (230459600710396113311) (200585915790318445000) := rfl
  have hInt2 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (230459600710396113311 : Int) * (230459600710396113311 : Int) * (40234709613440722488007594507218025000000 : Int) = (53111627559595208735078109007375151382721 : Int) * 200585915790318445000 * 200585915790318445000 := rfl
  have hBridge6 : (q11EdgeS001G030082P08U * q11EdgeS001G030082P08U) = N3.frac (53111627559595208735078109007375151382721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08U ^ 2) = (q11EdgeS001G030082P08U * q11EdgeS001G030082P08U) := pow_two q11EdgeS001G030082P08U
  have hBridge8 : (q11EdgeS001G030082P08U ^ 2) = N3.frac (53111627559595208735078109007375151382721) (40234709613440722488007594507218025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt10 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4957903586000000 : Int) * (4957903586000000 : Int) * (1609388384537628899520303780288721 : Int) = (24580807968071659396000000000000 : Int) * 40117183158063689 * 40117183158063689 := rfl
  have hBridge14 : (q11EdgeS001G030082Y * q11EdgeS001G030082Y) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS001G030082Y ^ 2) = (q11EdgeS001G030082Y * q11EdgeS001G030082Y) := pow_two q11EdgeS001G030082Y
  have hBridge16 : (q11EdgeS001G030082Y ^ 2) = N3.frac (24580807968071659396000000000000) (1609388384537628899520303780288721) := hBridge15.trans hBridge14
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1609388384537628899520303780288721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((53111627559595208735078109007375151382721 : Int) * 1609388384537628899520303780288721 + (24580807968071659396000000000000 : Int) * 40234709613440722488007594507218025000000) * (40234709613440722488007594507218025000000 : Int) = (53726147758797000219978109007375151382721 : Int) * 40234709613440722488007594507218025000000 * 1609388384537628899520303780288721 := rfl
  have hBridge21 : ((q11EdgeS001G030082P08U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = N3.frac (53726147758797000219978109007375151382721) (40234709613440722488007594507218025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS001G030082P08LogArgument = N3.frac (53726147758797000219978109007375151382721) (40234709613440722488007594507218025000000) := rfl
  have hInt23 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53726147758797000219978109007375151382721 : Int) * 40234709613440722488007594507218025000000 = (53726147758797000219978109007375151382721 : Int) * 40234709613440722488007594507218025000000 := rfl
  have hBridge26 : ((q11EdgeS001G030082P08U ^ 2) + (q11EdgeS001G030082Y ^ 2)) = q11EdgeS001G030082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS001G030082P08AtanArgument_exact : q11EdgeS001G030082P08U / q11EdgeS001G030082Y = q11EdgeS001G030082P08AtanArgument := by
  have hBridge1 : q11EdgeS001G030082P08U = N3.frac (230459600710396113311) (200585915790318445000) := rfl
  have hBridge2 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
  have hInt3 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4957903586000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (230459600710396113311 : Int) * 40117183158063689 * (24789517930000000000 : Int) = (230459600710396113311 : Int) * 200585915790318445000 * (4957903586000000 : Int) := rfl
  have hBridge8 : (q11EdgeS001G030082P08U / q11EdgeS001G030082Y) = N3.frac (230459600710396113311) (24789517930000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS001G030082P08AtanArgument = N3.frac (230459600710396113311) (24789517930000000000) := rfl
  have hInt10 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (230459600710396113311 : Int) * 24789517930000000000 = (230459600710396113311 : Int) * 24789517930000000000 := rfl
  have hBridge13 : (q11EdgeS001G030082P08U / q11EdgeS001G030082Y) = q11EdgeS001G030082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS001G030082P08LogK : Int := 1
def q11EdgeS001G030082P08LogDown : Rat := ((734099049601 : Rat) / 1099511627776)
def q11EdgeS001G030082P08LogUp : Rat := ((367049524801 : Rat) / 549755813888)
def q11EdgeS001G030082P08LogY : Rat := ((-365412578175 : Rat) / 1833610677377)
theorem q11EdgeS001G030082P08LogK_exact : logRed q11EdgeS001G030082P08LogArgument = q11EdgeS001G030082P08LogK := by
  have hBridge1 : q11EdgeS001G030082P08LogArgument = N3.frac (53726147758797000219978109007375151382721) (40234709613440722488007594507218025000000) := rfl
  have hInt2 : (40234709613440722488007594507218025000000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (1140354772920070720319818953968956927681 : Int) * 53726147758797000219978109007375151382721 + (-1522736702115688644442002162965747031646 : Int) * 40234709613440722488007594507218025000000 = 1 := rfl
  have hBridge4 : q11EdgeS001G030082P08LogArgument.num = (53726147758797000219978109007375151382721 : Int) ∧ q11EdgeS001G030082P08LogArgument.den = (40234709613440722488007594507218025000000 : Nat) := N3.canonical hInt2 (1140354772920070720319818953968956927681) (-1522736702115688644442002162965747031646) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 135 ≤ 53726147758797000219978109007375151382721 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (53726147758797000219978109007375151382721 : Nat) < 2 ^ (135 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 53726147758797000219978109007375151382721 = 135 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 134 ≤ 40234709613440722488007594507218025000000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (40234709613440722488007594507218025000000 : Nat) < 2 ^ (134 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 40234709613440722488007594507218025000000 = 134 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (80469419226881444976015189014436050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53726147758797000219978109007375151382721 : Int) * 1 * (80469419226881444976015189014436050000000 : Int) = (53726147758797000219978109007375151382721 : Int) * 40234709613440722488007594507218025000000 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS001G030082P08LogArgument / pow2z (1 : Int)) = N3.frac (53726147758797000219978109007375151382721) (80469419226881444976015189014436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (80469419226881444976015189014436050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80469419226881444976015189014436049999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (53726147758797000219978109007375151382721 : Int) * 3 ≤ (4 : Int) * 80469419226881444976015189014436050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 160699233631134779244126429035618745851837 rfl
  have hBridge42 : (q11EdgeS001G030082P08LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (80469419226881444976015189014436050000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 80469419226881444976015189014436049999999 rfl
  have hInt45 : (2 : Int) * 80469419226881444976015189014436050000000 ≤ (53726147758797000219978109007375151382721 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 239604822628110707903948993253354148163 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS001G030082P08LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (135 : Int) - 134 = 1 := rfl
  have he : (Nat.log2 q11EdgeS001G030082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS001G030082P08LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 53726147758797000219978109007375151382721 : Int) - (Nat.log2 40234709613440722488007594507218025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS001G030082P08LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS001G030082P08LogDown_exact : rdn (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK) = q11EdgeS001G030082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogArgument = N3.frac (53726147758797000219978109007375151382721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80469419226881444976015189014436050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53726147758797000219978109007375151382721 : Int) * 1 * (80469419226881444976015189014436050000000 : Int) = (53726147758797000219978109007375151382721 : Int) * 40234709613440722488007594507218025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK) = N3.frac (53726147758797000219978109007375151382721) (80469419226881444976015189014436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80469419226881444976015189014436050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (734099049601 : Int) * 80469419226881444976015189014436050000000 ≤ (53726147758797000219978109007375151382721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10678987419634214147540111917467820058496 rfl
  have hInt18 : (53726147758797000219978109007375151382721 : Int) * 1099511627776 < ((734099049601 : Int)+1) * 80469419226881444976015189014436050000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 69790431807247230828475077096968229941503 rfl
  have hBridge19 : (rdn (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK)) = N3.frac (734099049601) 1099511627776 := root129_rdn_cert (734099049601 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P08LogDown = N3.frac (734099049601) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734099049601 : Int) * 1099511627776 = (734099049601 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK)) = q11EdgeS001G030082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P08LogUp_exact : rup (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK) = q11EdgeS001G030082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS001G030082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS001G030082P08LogK]
  have hBridge8 : pow2z q11EdgeS001G030082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogArgument = N3.frac (53726147758797000219978109007375151382721) (40234709613440722488007594507218025000000) := rfl
  have hInt10 : (40234709613440722488007594507218025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (80469419226881444976015189014436050000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (53726147758797000219978109007375151382721 : Int) * 1 * (80469419226881444976015189014436050000000 : Int) = (53726147758797000219978109007375151382721 : Int) * 40234709613440722488007594507218025000000 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK) = N3.frac (53726147758797000219978109007375151382721) (80469419226881444976015189014436050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (80469419226881444976015189014436050000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((734099049602 : Int)-1) * 80469419226881444976015189014436050000000 < (53726147758797000219978109007375151382721 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 10678987419634214147540111917467820058495 rfl
  have hInt18 : (53726147758797000219978109007375151382721 : Int) * 1099511627776 ≤ (734099049602 : Int) * 80469419226881444976015189014436050000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 69790431807247230828475077096968229941504 rfl
  have hBridge19 : (rup (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK)) = N3.frac (734099049602) 1099511627776 := root129_rup_cert (734099049602 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS001G030082P08LogUp = N3.frac (367049524801) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (734099049602 : Int) * 549755813888 = (367049524801 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS001G030082P08LogArgument / pow2z q11EdgeS001G030082P08LogK)) = q11EdgeS001G030082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS001G030082P08LogY_exact : logCoordinate q11EdgeS001G030082P08LogDown = q11EdgeS001G030082P08LogY := by
  have hBridge1 : q11EdgeS001G030082P08LogDown = N3.frac (734099049601) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((734099049601 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-365412578175 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS001G030082P08LogDown - (1 : Rat)) = N3.frac (-365412578175) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((734099049601 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (1833610677377 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS001G030082P08LogDown + (1 : Rat)) = N3.frac (1833610677377) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-365412578175 : Int) * 1099511627776 * (1833610677377 : Int) = (-365412578175 : Int) * 1099511627776 * (1833610677377 : Int) := rfl
  have hBridge19 : ((q11EdgeS001G030082P08LogDown - (1 : Rat)) / (q11EdgeS001G030082P08LogDown + (1 : Rat))) = N3.frac (-365412578175) (1833610677377) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS001G030082P08LogDown = ((q11EdgeS001G030082P08LogDown - (1 : Rat)) / (q11EdgeS001G030082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS001G030082P08LogDown = N3.frac (-365412578175) (1833610677377) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt23 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-365412578175 : Int) * 1833610677377 = (-365412578175 : Int) * 1833610677377 := rfl
  have hBridge26 : logCoordinate q11EdgeS001G030082P08LogDown = q11EdgeS001G030082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS001G030082P08LogH0 : Rat := ((33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348 : Rat) / 33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973)
def q11EdgeS001G030082P08LogH1 : Rat := ((10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837 : Rat) / 29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511)
def q11EdgeS001G030082P08LogH2 : Rat := ((3012061656213862687455096298251436798560325450938152300394834898892289016928 : Rat) / 14631993684916768930142626396687408869149843389885150825529858527089584475265)
def q11EdgeS001G030082P08LogH3 : Rat := ((128308633857417725431689268509525038991828525450551 : Rat) / 870400721165486602106828449372753943993847534881357)
def q11EdgeS001G030082P08LogH4 : Rat := ((38185146448696852952577044 : Rat) / 332850683502903137180412771)
def q11EdgeS001G030082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P08LogP1 : Rat := ((133526352288500486330625 : Rat) / 3362128116190940779600129)
def q11EdgeS001G030082P08LogP2 : Rat := ((17829286755472739063140974873007142476812890625 : Rat) / 11303905469681644183205564277568233038881136816641)
def q11EdgeS001G030082P08LogP3 : Rat := ((2380679624363948782431168349511837295000403575150999157773605712890625 : Rat) / 38005178402381218000370458173214049010778813999701690455921710459972946689)
def q11EdgeS001G030082P08LogP4 : Rat := ((317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625 : Rat) / 127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881)
def q11EdgeS001G030082P08LogP5 : Rat := ((42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625 : Rat) / 429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649)
def q11EdgeS001G030082P08LogP6 : Rat := ((5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625 : Rat) / 1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721)
theorem q11EdgeS001G030082P08LogH6_exact : hsum (q11EdgeS001G030082P08LogY ^ 2) 6 0 = q11EdgeS001G030082P08LogH6 := by
  have hBridge1 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt2 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge6 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge8 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS001G030082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS001G030082P08LogH5_exact : hsum (q11EdgeS001G030082P08LogY ^ 2) 5 1 = q11EdgeS001G030082P08LogH5 := by
  have hBridge1 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt2 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge6 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge8 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P08LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133526352288500486330625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 3362128116190940779600129 * 1 := rfl
  have hBridge23 : ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH6)) = q11EdgeS001G030082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 5 0 q11EdgeS001G030082P08LogH6 q11EdgeS001G030082P08LogH5 q11EdgeS001G030082P08LogH6_exact hBridge32
theorem q11EdgeS001G030082P08LogH4_exact : hsum (q11EdgeS001G030082P08LogY ^ 2) 4 2 = q11EdgeS001G030082P08LogH4 := by
  have hBridge1 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt2 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge6 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge8 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogH4 = N3.frac (38185146448696852952577044) (332850683502903137180412771) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P08LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (36983409278100348575601419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133526352288500486330625 : Int) * (1 : Int) * (36983409278100348575601419 : Int) = (133526352288500486330625 : Int) * 3362128116190940779600129 * 11 := rfl
  have hBridge23 : ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH5) = N3.frac (133526352288500486330625) (36983409278100348575601419) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (36983409278100348575601419 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (332850683502903137180412771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 36983409278100348575601419 + (133526352288500486330625 : Int) * 9) * (332850683502903137180412771 : Int) = (38185146448696852952577044 : Int) * 9 * 36983409278100348575601419 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH5)) = N3.frac (38185146448696852952577044) (332850683502903137180412771) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332850683502903137180412771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (332850683502903137180412771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (38185146448696852952577044 : Int) * 332850683502903137180412771 = (38185146448696852952577044 : Int) * 332850683502903137180412771 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH5)) = q11EdgeS001G030082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 4 1 q11EdgeS001G030082P08LogH5 q11EdgeS001G030082P08LogH4 q11EdgeS001G030082P08LogH5_exact hBridge32
theorem q11EdgeS001G030082P08LogH3_exact : hsum (q11EdgeS001G030082P08LogY ^ 2) 3 3 = q11EdgeS001G030082P08LogH3 := by
  have hBridge1 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt2 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge6 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge8 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogH3 = N3.frac (128308633857417725431689268509525038991828525450551) (870400721165486602106828449372753943993847534881357) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P08LogH4 = N3.frac (38185146448696852952577044) (332850683502903137180412771) := rfl
  have hInt19 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (332850683502903137180412771 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (124342960166498086015261207053250563427692504983051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133526352288500486330625 : Int) * (38185146448696852952577044 : Int) * (124342960166498086015261207053250563427692504983051 : Int) = (566524812988519916632580208039210794876574352500 : Int) * 3362128116190940779600129 * 332850683502903137180412771 := rfl
  have hBridge23 : ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH4) = N3.frac (566524812988519916632580208039210794876574352500) (124342960166498086015261207053250563427692504983051) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (124342960166498086015261207053250563427692504983051 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (870400721165486602106828449372753943993847534881357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 124342960166498086015261207053250563427692504983051 + (566524812988519916632580208039210794876574352500 : Int) * 7) * (870400721165486602106828449372753943993847534881357 : Int) = (128308633857417725431689268509525038991828525450551 : Int) * 7 * 124342960166498086015261207053250563427692504983051 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH4)) = N3.frac (128308633857417725431689268509525038991828525450551) (870400721165486602106828449372753943993847534881357) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (870400721165486602106828449372753943993847534881357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (870400721165486602106828449372753943993847534881357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (128308633857417725431689268509525038991828525450551 : Int) * 870400721165486602106828449372753943993847534881357 = (128308633857417725431689268509525038991828525450551 : Int) * 870400721165486602106828449372753943993847534881357 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH4)) = q11EdgeS001G030082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 3 2 q11EdgeS001G030082P08LogH4 q11EdgeS001G030082P08LogH3 q11EdgeS001G030082P08LogH4_exact hBridge32
theorem q11EdgeS001G030082P08LogH2_exact : hsum (q11EdgeS001G030082P08LogY ^ 2) 2 4 = q11EdgeS001G030082P08LogH2 := by
  have hBridge1 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt2 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge6 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge8 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogH2 = N3.frac (3012061656213862687455096298251436798560325450938152300394834898892289016928) (14631993684916768930142626396687408869149843389885150825529858527089584475265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P08LogH3 = N3.frac (128308633857417725431689268509525038991828525450551) (870400721165486602106828449372753943993847534881357) := rfl
  have hInt19 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (870400721165486602106828449372753943993847534881357 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2926398736983353786028525279337481773829968677977030165105971705417916895053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133526352288500486330625 : Int) * (128308633857417725431689268509525038991828525450551 : Int) * (2926398736983353786028525279337481773829968677977030165105971705417916895053 : Int) = (17132583846101780285314203782791004946071354592224427057772638694874424375 : Int) * 3362128116190940779600129 * 870400721165486602106828449372753943993847534881357 := rfl
  have hBridge23 : ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH3) = N3.frac (17132583846101780285314203782791004946071354592224427057772638694874424375) (2926398736983353786028525279337481773829968677977030165105971705417916895053) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2926398736983353786028525279337481773829968677977030165105971705417916895053 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (14631993684916768930142626396687408869149843389885150825529858527089584475265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2926398736983353786028525279337481773829968677977030165105971705417916895053 + (17132583846101780285314203782791004946071354592224427057772638694874424375 : Int) * 5) * (14631993684916768930142626396687408869149843389885150825529858527089584475265 : Int) = (3012061656213862687455096298251436798560325450938152300394834898892289016928 : Int) * 5 * 2926398736983353786028525279337481773829968677977030165105971705417916895053 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH3)) = N3.frac (3012061656213862687455096298251436798560325450938152300394834898892289016928) (14631993684916768930142626396687408869149843389885150825529858527089584475265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14631993684916768930142626396687408869149843389885150825529858527089584475265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (14631993684916768930142626396687408869149843389885150825529858527089584475265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (3012061656213862687455096298251436798560325450938152300394834898892289016928 : Int) * 14631993684916768930142626396687408869149843389885150825529858527089584475265 = (3012061656213862687455096298251436798560325450938152300394834898892289016928 : Int) * 14631993684916768930142626396687408869149843389885150825529858527089584475265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH3)) = q11EdgeS001G030082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 2 3 q11EdgeS001G030082P08LogH3 q11EdgeS001G030082P08LogH2 q11EdgeS001G030082P08LogH3_exact hBridge32
theorem q11EdgeS001G030082P08LogH1_exact : hsum (q11EdgeS001G030082P08LogY ^ 2) 1 5 = q11EdgeS001G030082P08LogH1 := by
  have hBridge1 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt2 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge6 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge8 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogH1 = N3.frac (10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837) (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P08LogH2 = N3.frac (3012061656213862687455096298251436798560325450938152300394834898892289016928) (14631993684916768930142626396687408869149843389885150825529858527089584475265) := rfl
  have hInt19 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (14631993684916768930142626396687408869149843389885150825529858527089584475265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (9838927472797391644241987249241270381744694916782842752648249146863557913948449876247430114598261837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133526352288500486330625 : Int) * (3012061656213862687455096298251436798560325450938152300394834898892289016928 : Int) * (9838927472797391644241987249241270381744694916782842752648249146863557913948449876247430114598261837 : Int) = (80437921164459293832064472573597614146500157917769147745992832102746131579658123627690656645964000 : Int) * 3362128116190940779600129 * 14631993684916768930142626396687408869149843389885150825529858527089584475265 := rfl
  have hBridge23 : ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH2) = N3.frac (80437921164459293832064472573597614146500157917769147745992832102746131579658123627690656645964000) (9838927472797391644241987249241270381744694916782842752648249146863557913948449876247430114598261837) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (9838927472797391644241987249241270381744694916782842752648249146863557913948449876247430114598261837 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 9838927472797391644241987249241270381744694916782842752648249146863557913948449876247430114598261837 + (80437921164459293832064472573597614146500157917769147745992832102746131579658123627690656645964000 : Int) * 3) * (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 : Int) = (10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837 : Int) * 3 * 9838927472797391644241987249241270381744694916782842752648249146863557913948449876247430114598261837 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH2)) = N3.frac (10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837) (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837 : Int) * 29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 = (10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837 : Int) * 29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH2)) = q11EdgeS001G030082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 1 4 q11EdgeS001G030082P08LogH2 q11EdgeS001G030082P08LogH1 q11EdgeS001G030082P08LogH2_exact hBridge32
theorem q11EdgeS001G030082P08LogH0_exact : hsum (q11EdgeS001G030082P08LogY ^ 2) 0 6 = q11EdgeS001G030082P08LogH0 := by
  have hBridge1 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt2 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge6 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge8 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS001G030082P08LogH0 = N3.frac (33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348) (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS001G030082P08LogH1 = N3.frac (10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837) (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511) := rfl
  have hInt19 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (133526352288500486330625 : Int) * (10080241236290769525738180666962063224184195390536150195886227643171796308687424247130502084536153837 : Int) * (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) = (448659280823343655014832325271487176780073051102568978988437372437491401554226499689561827740540610828542780748343548119375 : Int) * 3362128116190940779600129 * 29516782418392174932725961747723811145234084750348528257944747440590673741845349628742290343794785511 := rfl
  have hBridge23 : ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH1) = N3.frac (448659280823343655014832325271487176780073051102568978988437372437491401554226499689561827740540610828542780748343548119375) (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 + (448659280823343655014832325271487176780073051102568978988437372437491401554226499689561827740540610828542780748343548119375 : Int) * 1) * (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) = (33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348 : Int) * 1 * 33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH1)) = N3.frac (33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348) (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348 : Int) * 33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 = (33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348 : Int) * 33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS001G030082P08LogY ^ 2) * q11EdgeS001G030082P08LogH1)) = q11EdgeS001G030082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 0 5 q11EdgeS001G030082P08LogH1 q11EdgeS001G030082P08LogH0 q11EdgeS001G030082P08LogH1_exact hBridge32
theorem q11EdgeS001G030082P08LogP0_exact : (q11EdgeS001G030082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P08LogP0 := by
  have hBridge1 : q11EdgeS001G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS001G030082P08LogP1_exact : (q11EdgeS001G030082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P08LogP1 := by
  have hBridge1 : q11EdgeS001G030082P08LogP1 = N3.frac (133526352288500486330625) (3362128116190940779600129) := rfl
  have hBridge2 : q11EdgeS001G030082P08LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt4 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge8 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge10 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (133526352288500486330625 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1 * 3362128116190940779600129 := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogP0 * (q11EdgeS001G030082P08LogY ^ 2)) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (133526352288500486330625 : Int) * 3362128116190940779600129 = (133526352288500486330625 : Int) * 3362128116190940779600129 := rfl
  have hBridge19 : (q11EdgeS001G030082P08LogP0 * (q11EdgeS001G030082P08LogY ^ 2)) = q11EdgeS001G030082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 0 q11EdgeS001G030082P08LogP0 q11EdgeS001G030082P08LogP1 q11EdgeS001G030082P08LogP0_exact hBridge19
theorem q11EdgeS001G030082P08LogP2_exact : (q11EdgeS001G030082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P08LogP2 := by
  have hBridge1 : q11EdgeS001G030082P08LogP2 = N3.frac (17829286755472739063140974873007142476812890625) (11303905469681644183205564277568233038881136816641) := rfl
  have hBridge2 : q11EdgeS001G030082P08LogP1 = N3.frac (133526352288500486330625) (3362128116190940779600129) := rfl
  have hBridge3 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt4 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge8 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge10 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge9.trans hBridge8
  have hInt11 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11303905469681644183205564277568233038881136816641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (133526352288500486330625 : Int) * (133526352288500486330625 : Int) * (11303905469681644183205564277568233038881136816641 : Int) = (17829286755472739063140974873007142476812890625 : Int) * 3362128116190940779600129 * 3362128116190940779600129 := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogP1 * (q11EdgeS001G030082P08LogY ^ 2)) = N3.frac (17829286755472739063140974873007142476812890625) (11303905469681644183205564277568233038881136816641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11303905469681644183205564277568233038881136816641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11303905469681644183205564277568233038881136816641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (17829286755472739063140974873007142476812890625 : Int) * 11303905469681644183205564277568233038881136816641 = (17829286755472739063140974873007142476812890625 : Int) * 11303905469681644183205564277568233038881136816641 := rfl
  have hBridge19 : (q11EdgeS001G030082P08LogP1 * (q11EdgeS001G030082P08LogY ^ 2)) = q11EdgeS001G030082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 1 q11EdgeS001G030082P08LogP1 q11EdgeS001G030082P08LogP2 q11EdgeS001G030082P08LogP1_exact hBridge19
theorem q11EdgeS001G030082P08LogP3_exact : (q11EdgeS001G030082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P08LogP3 := by
  have hBridge1 : q11EdgeS001G030082P08LogP3 = N3.frac (2380679624363948782431168349511837295000403575150999157773605712890625) (38005178402381218000370458173214049010778813999701690455921710459972946689) := rfl
  have hBridge2 : q11EdgeS001G030082P08LogP2 = N3.frac (17829286755472739063140974873007142476812890625) (11303905469681644183205564277568233038881136816641) := rfl
  have hBridge3 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt4 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge8 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge10 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge9.trans hBridge8
  have hInt11 : (11303905469681644183205564277568233038881136816641 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (38005178402381218000370458173214049010778813999701690455921710459972946689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (17829286755472739063140974873007142476812890625 : Int) * (133526352288500486330625 : Int) * (38005178402381218000370458173214049010778813999701690455921710459972946689 : Int) = (2380679624363948782431168349511837295000403575150999157773605712890625 : Int) * 11303905469681644183205564277568233038881136816641 * 3362128116190940779600129 := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogP2 * (q11EdgeS001G030082P08LogY ^ 2)) = N3.frac (2380679624363948782431168349511837295000403575150999157773605712890625) (38005178402381218000370458173214049010778813999701690455921710459972946689) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (38005178402381218000370458173214049010778813999701690455921710459972946689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (38005178402381218000370458173214049010778813999701690455921710459972946689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2380679624363948782431168349511837295000403575150999157773605712890625 : Int) * 38005178402381218000370458173214049010778813999701690455921710459972946689 = (2380679624363948782431168349511837295000403575150999157773605712890625 : Int) * 38005178402381218000370458173214049010778813999701690455921710459972946689 := rfl
  have hBridge19 : (q11EdgeS001G030082P08LogP2 * (q11EdgeS001G030082P08LogY ^ 2)) = q11EdgeS001G030082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 2 q11EdgeS001G030082P08LogP2 q11EdgeS001G030082P08LogP3 q11EdgeS001G030082P08LogP2_exact hBridge19
theorem q11EdgeS001G030082P08LogP4_exact : (q11EdgeS001G030082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P08LogP4 := by
  have hBridge1 : q11EdgeS001G030082P08LogP4 = N3.frac (317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625) (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881) := rfl
  have hBridge2 : q11EdgeS001G030082P08LogP3 = N3.frac (2380679624363948782431168349511837295000403575150999157773605712890625) (38005178402381218000370458173214049010778813999701690455921710459972946689) := rfl
  have hBridge3 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt4 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge8 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge10 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge9.trans hBridge8
  have hInt11 : (38005178402381218000370458173214049010778813999701690455921710459972946689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2380679624363948782431168349511837295000403575150999157773605712890625 : Int) * (133526352288500486330625 : Int) * (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 : Int) = (317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625 : Int) * 38005178402381218000370458173214049010778813999701690455921710459972946689 * 3362128116190940779600129 := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogP3 * (q11EdgeS001G030082P08LogY ^ 2)) = N3.frac (317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625) (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625 : Int) * 127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 = (317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625 : Int) * 127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 := rfl
  have hBridge19 : (q11EdgeS001G030082P08LogP3 * (q11EdgeS001G030082P08LogY ^ 2)) = q11EdgeS001G030082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 3 q11EdgeS001G030082P08LogP3 q11EdgeS001G030082P08LogP4 q11EdgeS001G030082P08LogP3_exact hBridge19
theorem q11EdgeS001G030082P08LogP5_exact : (q11EdgeS001G030082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P08LogP5 := by
  have hBridge1 : q11EdgeS001G030082P08LogP5 = N3.frac (42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625) (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649) := rfl
  have hBridge2 : q11EdgeS001G030082P08LogP4 = N3.frac (317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625) (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881) := rfl
  have hBridge3 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt4 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge8 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge10 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge9.trans hBridge8
  have hInt11 : (127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (317883466208875630659284466224007511392239685835563773979291225166219553930220166168212890625 : Int) * (133526352288500486330625 : Int) * (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 : Int) = (42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625 : Int) * 127778278867498592782363470769367147814866167750426529255172066842383869012317530860356235254522881 * 3362128116190940779600129 := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogP4 * (q11EdgeS001G030082P08LogY ^ 2)) = N3.frac (42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625) (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625 : Int) * 429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 = (42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625 : Int) * 429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 := rfl
  have hBridge19 : (q11EdgeS001G030082P08LogP4 * (q11EdgeS001G030082P08LogY ^ 2)) = q11EdgeS001G030082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 4 q11EdgeS001G030082P08LogP4 q11EdgeS001G030082P08LogP5 q11EdgeS001G030082P08LogP4_exact hBridge19
theorem q11EdgeS001G030082P08LogP6_exact : (q11EdgeS001G030082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P08LogP6 := by
  have hBridge1 : q11EdgeS001G030082P08LogP6 = N3.frac (5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625) (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721) := rfl
  have hBridge2 : q11EdgeS001G030082P08LogP5 = N3.frac (42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625) (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649) := rfl
  have hBridge3 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hInt4 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge8 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge10 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge9.trans hBridge8
  have hInt11 : (429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (42445819695695967581359027679228512121406884908873072048913991848458835835262494757428353689240469136142730712890625 : Int) * (133526352288500486330625 : Int) * (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 : Int) = (5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625 : Int) * 429606944018903741566941763810774760752823205261009735903109481812754713268475924293600227189467861630122785278525861051649 * 3362128116190940779600129 := rfl
  have hBridge15 : (q11EdgeS001G030082P08LogP5 * (q11EdgeS001G030082P08LogY ^ 2)) = N3.frac (5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625) (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625 : Int) * 1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 = (5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625 : Int) * 1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 := rfl
  have hBridge19 : (q11EdgeS001G030082P08LogP5 * (q11EdgeS001G030082P08LogY ^ 2)) = q11EdgeS001G030082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08LogY ^ 2) 5 q11EdgeS001G030082P08LogP5 q11EdgeS001G030082P08LogP6 q11EdgeS001G030082P08LogP5_exact hBridge19
def q11EdgeS001G030082P08LogPositive : QI := ⟨((79486377851 : Rat) / 274877906944), ((79486378747 : Rat) / 274877906944)⟩
theorem q11EdgeS001G030082P08LogPositive_exact : logPos q11EdgeS001G030082P08LogArgument q11EdgeS001G030082P08LogK = q11EdgeS001G030082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS001G030082P08LogArgument q11EdgeS001G030082P08LogK q11EdgeS001G030082P08LogDown q11EdgeS001G030082P08LogUp q11EdgeS001G030082P08LogY q11EdgeS001G030082P08LogH0 q11EdgeS001G030082P08LogP6 q11EdgeS001G030082P08LogPositive
    q11EdgeS001G030082P08LogDown_exact q11EdgeS001G030082P08LogUp_exact q11EdgeS001G030082P08LogY_exact q11EdgeS001G030082P08LogH0_exact q11EdgeS001G030082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P08LogDown = N3.frac (734099049601) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P08LogUp = N3.frac (367049524801) (549755813888) := rfl
  have hBridge6 : q11EdgeS001G030082P08LogY = N3.frac (-365412578175) (1833610677377) := rfl
  have hBridge7 : q11EdgeS001G030082P08LogH0 = N3.frac (33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348) (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973) := rfl
  have hBridge8 : q11EdgeS001G030082P08LogP6 = N3.frac (5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625) (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (734099049601 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 734099049600 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS001G030082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1833610677377 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1833610677376 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-365412578175 : Int) * 1 < (0 : Int) * 1833610677377 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 365412578174 rfl
  have hBridge16 : q11EdgeS001G030082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS001G030082P08LogY) = N3.frac (365412578175) (1833610677377) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-365412578175) (1833610677377))
  have hInt18 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-365412578175 : Int) * (33528393970278931755669348138701143754747459856200318643527867472019604323226872670296779321329565956347997247194834849096348 : Int) * (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 : Int) = (-12251696882746748776724015676184422435243569202086473194788036830410403289893707577895592874206063464962831181595267388751633591657004900 : Int) * 1833610677377 * 33079734689455588100654515813429656577967386805097749664539430099582112921672646170607217493589025345519454466446491300976973 := rfl
  have hBridge22 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0) = N3.frac (-12251696882746748776724015676184422435243569202086473194788036830410403289893707577895592874206063464962831181595267388751633591657004900) (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12251696882746748776724015676184422435243569202086473194788036830410403289893707577895592874206063464962831181595267388751633591657004900 : Int) * (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 : Int) = (-24503393765493497553448031352368844870487138404172946389576073660820806579787415155791185748412126929925662363190534777503267183314009800 : Int) * 1 * 60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) = N3.frac (-24503393765493497553448031352368844870487138404172946389576073660820806579787415155791185748412126929925662363190534777503267183314009800) (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (2648455500518463764618915890423436516782917422465444288889080789391123914686532176635754755165339620636821696483710128363351840040347322059590642385604067762817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (365412578175 : Int) * (5667635473861672277159442060626212705490948828093377861820749214703307037902074931742681242614215973218247938560952615423262119293212890625 : Int) * (2648455500518463764618915890423436516782917422465444288889080789391123914686532176635754755165339620636821696483710128363351840040347322059590642385604067762817 : Int) = (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375 : Int) * 1833610677377 * 1444393585396823789832411257090764351422730759970959087287224175278861773668872068834811865144159796729561393755270701293813847950548065761636062721 := rfl
  have hBridge32 : ((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) = N3.frac (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375) (2648455500518463764618915890423436516782917422465444288889080789391123914686532176635754755165339620636821696483710128363351840040347322059590642385604067762817) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1833610677377 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-365412578175 : Int) * (-365412578175 : Int) * (3362128116190940779600129 : Int) = (133526352288500486330625 : Int) * 1833610677377 * 1833610677377 := rfl
  have hBridge37 : (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) = N3.frac (133526352288500486330625) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS001G030082P08LogY ^ 2) = (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogY) := pow_two q11EdgeS001G030082P08LogY
  have hBridge39 : (q11EdgeS001G030082P08LogY ^ 2) = N3.frac (133526352288500486330625) (3362128116190940779600129) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 3362128116190940779600129 - (133526352288500486330625 : Int) * 1) * (3362128116190940779600129 : Int) = (3228601763902440293269504 : Int) * 1 * 3362128116190940779600129 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2)) = N3.frac (3228601763902440293269504) (3362128116190940779600129) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (2648455500518463764618915890423436516782917422465444288889080789391123914686532176635754755165339620636821696483710128363351840040347322059590642385604067762817 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3362128116190940779600129 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (2543272536050324038969583469270599313000426001139761690666054800278718052616982047435754362115405952436600420782597398621175855554475181267533075006258719752192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (3228601763902440293269504 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375 : Int) * 3362128116190940779600129 * (2543272536050324038969583469270599313000426001139761690666054800278718052616982047435754362115405952436600420782597398621175855554475181267533075006258719752192 : Int) = (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375 : Int) * 2648455500518463764618915890423436516782917422465444288889080789391123914686532176635754755165339620636821696483710128363351840040347322059590642385604067762817 * (3228601763902440293269504 : Int) := rfl
  have hBridge50 : (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))) = N3.frac (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375) (2543272536050324038969583469270599313000426001139761690666054800278718052616982047435754362115405952436600420782597398621175855554475181267533075006258719752192) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (2543272536050324038969583469270599313000426001139761690666054800278718052616982047435754362115405952436600420782597398621175855554475181267533075006258719752192 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375 : Int) * (1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 : Int) = (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375 : Int) * 1 * 2543272536050324038969583469270599313000426001139761690666054800278718052616982047435754362115405952436600420782597398621175855554475181267533075006258719752192 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2)))) = N3.frac (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375) (1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS001G030082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS001G030082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS001G030082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS001G030082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((367049524801 : Int) * 1099511627776 - (734099049601 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS001G030082P08LogUp - q11EdgeS001G030082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (734099049601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (734099049601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (734099049601 : Int) = (1 : Int) * 1099511627776 * (734099049601 : Int) := rfl
  have hBridge77 : ((q11EdgeS001G030082P08LogUp - q11EdgeS001G030082P08LogDown) / q11EdgeS001G030082P08LogDown) = N3.frac (1) (734099049601) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24503393765493497553448031352368844870487138404172946389576073660820806579787415155791185748412126929925662363190534777503267183314009800 : Int) * 1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 - (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375 : Int) * 60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821) * (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) = (-39555850325903129691775169042879781903521679342413275797075371785646177986933172367941250304523899640566538247393435278786768230745256127201893314911131505991475 : Int) * 60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 * 1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) = N3.frac (-39555850325903129691775169042879781903521679342413275797075371785646177986933172367941250304523899640566538247393435278786768230745256127201893314911131505991475) (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS001G030082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-39555850325903129691775169042879781903521679342413275797075371785646177986933172367941250304523899640566538247393435278786768230745256127201893314911131505991475 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392) * (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 : Int) = (13501331283002659445819632958213701466949564106099722067463996203396566174858945336361481548491475539457657279947523281381169906990166773925063306799200450739716472138206673457 : Int) * 97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) + ((q11EdgeS001G030082P08LogK : Rat) * L2.lo)) = N3.frac (13501331283002659445819632958213701466949564106099722067463996203396566174858945336361481548491475539457657279947523281381169906990166773925063306799200450739716472138206673457) (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24503393765493497553448031352368844870487138404172946389576073660820806579787415155791185748412126929925662363190534777503267183314009800 : Int) * 1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 + (2071025290659881490113754888917959039699389590400596074132388870254842042418419643990130298550873335679946731185936694585823479879747331142425537109375 : Int) * 60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821) * (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) = (-39555850006965234930153419565361529010155987228707278875383576369258291967687497835504625130043833663732044552681638676152517264528440225720804318977598791147725 : Int) * 60655354731384105636599027597716710751467263933509856639094518941620300638941085288739145175824936918651148376152459032509325444409039821 * 1271636268025162019484791734635299656500213000569880845333027400139359026308491023717877181057702976218300210391298699310587927777237590633766537503129359876096 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) = N3.frac (-39555850006965234930153419565361529010155987228707278875383576369258291967687497835504625130043833663732044552681638676152517264528440225720804318977598791147725) (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (734099049601 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-39555850006965234930153419565361529010155987228707278875383576369258291967687497835504625130043833663732044552681638676152517264528440225720804318977598791147725 : Int) * 734099049601 + (1 : Int) * 97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392) * (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) = (-39555850006831852394525349882917547143046818733628754212287755491045909537527056632563727918966262414782200444451561392461807085786881260678240483033684963811533 : Int) * 97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 * 734099049601 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) + ((q11EdgeS001G030082P08LogUp - q11EdgeS001G030082P08LogDown) / q11EdgeS001G030082P08LogDown)) = N3.frac (-39555850006831852394525349882917547143046818733628754212287755491045909537527056632563727918966262414782200444451561392461807085786881260678240483033684963811533) (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS001G030082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-39555850006831852394525349882917547143046818733628754212287755491045909537527056632563727918966262414782200444451561392461807085786881260678240483033684963811533 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392) * (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 : Int) = (13501331435147700576528201127140022609134388845723478313238328581614334498040459525694564239008610699241313565177834205669810053798078106232196076534676866687984419996893578703 : Int) * 97915992637937475500328963566918073550516401043880825090643109810730645025753808826276542941443129168809116200129999846915270438847294478800023387740960710459392 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) + ((q11EdgeS001G030082P08LogUp - q11EdgeS001G030082P08LogDown) / q11EdgeS001G030082P08LogDown)) + ((q11EdgeS001G030082P08LogK : Rat) * L2.hi)) = N3.frac (13501331435147700576528201127140022609134388845723478313238328581614334498040459525694564239008610699241313565177834205669810053798078106232196076534676866687984419996893578703) (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (317945511404 : Int) * 46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 ≤ (13501331283002659445819632958213701466949564106099722067463996203396566174858945336361481548491475539457657279947523281381169906990166773925063306799200450739716472138206673457 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43156619524131089979805484018044718972101090593662603130732324463412864792853526260526433976231499154757096024107802080411888067022708254831084557843761189399770774212163141632 rfl
  have hInt115 : (13501331283002659445819632958213701466949564106099722067463996203396566174858945336361481548491475539457657279947523281381169906990166773925063306799200450739716472138206673457 : Int) * 1099511627776 < ((317945511404 : Int)+1) * 46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3533364147981124824047056745294358763092353202438406758223321007554735565038419018726830899868625761705380801668298005283030774743312748319866535706425306600229225787836858367 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) + ((q11EdgeS001G030082P08LogK : Rat) * L2.lo))) = N3.frac (317945511404) 1099511627776 := root129_rdn_cert (317945511404 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((317945514988 : Int)-1) * 46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 < (13501331435147700576528201127140022609134388845723478313238328581614334498040459525694564239008610699241313565177834205669810053798078106232196076534676866687984419996893578703 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 38186954017914815462591030229089384282983564754527085736534336813857483892072395594583301663413697644175140687539017717787877399061863192178379401664083979311703583177496854527 rfl
  have hInt119 : (13501331435147700576528201127140022609134388845723478313238328581614334498040459525694564239008610699241313565177834205669810053798078106232196076534676866687984419996893578703 : Int) * 1099511627776 ≤ (317945514988 : Int) * 46689983672112214803852540763339077735193443796101009888955645470967600357891945279253264876100124916462476825776100085694918841766021003150951093550186496000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 8503029654197399341261510534249693452209879041573924152421308657110116465819549684669963212686427272287336138237082367907041442704157810972571691886102516688296416822503145472 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) + ((q11EdgeS001G030082P08LogUp - q11EdgeS001G030082P08LogDown) / q11EdgeS001G030082P08LogDown)) + ((q11EdgeS001G030082P08LogK : Rat) * L2.hi))) = N3.frac (317945514988) 1099511627776 := root129_rup_cert (317945514988 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS001G030082P08LogPositive.lo = N3.frac (79486377851) (274877906944) := rfl
  have hBridge122 : q11EdgeS001G030082P08LogPositive.hi = N3.frac (79486378747) (274877906944) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (317945511404 : Int) * 274877906944 = (79486377851 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) + ((q11EdgeS001G030082P08LogK : Rat) * L2.lo))) = q11EdgeS001G030082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (317945514988 : Int) * 274877906944 = (79486378747 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS001G030082P08LogY * q11EdgeS001G030082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS001G030082P08LogY) * q11EdgeS001G030082P08LogP6) / ((1 : Rat) - (q11EdgeS001G030082P08LogY ^ 2))))) + ((q11EdgeS001G030082P08LogUp - q11EdgeS001G030082P08LogDown) / q11EdgeS001G030082P08LogDown)) + ((q11EdgeS001G030082P08LogK : Rat) * L2.hi))) = q11EdgeS001G030082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS001G030082P08LogValue : QI := ⟨((79486377851 : Rat) / 274877906944), ((79486378747 : Rat) / 274877906944)⟩
theorem q11EdgeS001G030082P08LogValue_exact : logI q11EdgeS001G030082P08LogArgument = q11EdgeS001G030082P08LogValue := by
  refine q11LogI082_exact q11EdgeS001G030082P08LogArgument q11EdgeS001G030082P08LogK q11EdgeS001G030082P08LogPositive q11EdgeS001G030082P08LogValue q11EdgeS001G030082P08LogK_exact q11EdgeS001G030082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P08LogArgument = N3.frac (53726147758797000219978109007375151382721) (40234709613440722488007594507218025000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (40234709613440722488007594507218025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40234709613440722488007594507218024999999 rfl
  have hInt7 : (0 : Int) * 40234709613440722488007594507218025000000 < (53726147758797000219978109007375151382721 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53726147758797000219978109007375151382720 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS001G030082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P08LogPositive.lo = N3.frac (79486377851) (274877906944) := rfl
  have hBridge10 : q11EdgeS001G030082P08LogPositive.hi = N3.frac (79486378747) (274877906944) := rfl
  have hBridge11 : q11EdgeS001G030082P08LogValue.lo = N3.frac (79486377851) (274877906944) := rfl
  have hBridge12 : q11EdgeS001G030082P08LogValue.hi = N3.frac (79486378747) (274877906944) := rfl
  have hInt13 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (79486377851 : Int) * 274877906944 = (79486377851 : Int) * 274877906944 := rfl
  have hBridge16 : q11EdgeS001G030082P08LogPositive.lo = q11EdgeS001G030082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (79486378747 : Int) * 274877906944 = (79486378747 : Int) * 274877906944 := rfl
  have hBridge20 : q11EdgeS001G030082P08LogPositive.hi = q11EdgeS001G030082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS001G030082P08AtanMagnitude : Rat := ((230459600710396113311 : Rat) / 24789517930000000000)
def q11EdgeS001G030082P08AtanReduced : Rat := ((24789517930000000000 : Rat) / 230459600710396113311)
def q11EdgeS001G030082P08AtanRatio : Rat := ((24789517930000000000 : Rat) / 230459600710396113311)
def q11EdgeS001G030082P08AtanDown : Rat := ((118269593139 : Rat) / 1099511627776)
def q11EdgeS001G030082P08AtanUp : Rat := ((29567398285 : Rat) / 274877906944)
def q11EdgeS001G030082P08AtanIndex : Nat := 0
theorem q11EdgeS001G030082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS001G030082P08AtanArgument = q11EdgeS001G030082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS001G030082P08AtanArgument = N3.frac (230459600710396113311) (24789517930000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (0 : Int) * 24789517930000000000 ≤ (230459600710396113311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230459600710396113311 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS001G030082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS001G030082P08AtanMagnitude = N3.frac (230459600710396113311) (24789517930000000000) := rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230459600710396113311 : Int) * 24789517930000000000 = (230459600710396113311 : Int) * 24789517930000000000 := rfl
  have hBridge11 : q11EdgeS001G030082P08AtanArgument = q11EdgeS001G030082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS001G030082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS001G030082P08AtanMagnitude = q11EdgeS001G030082P08AtanReduced := by
  have hBridge1 : q11EdgeS001G030082P08AtanMagnitude = N3.frac (230459600710396113311) (24789517930000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt5 : (1 : Int) * 24789517930000000000 < (230459600710396113311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205670082780396113310 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS001G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (24789517930000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 24789517930000000000 * (230459600710396113311 : Int) = (24789517930000000000 : Int) * 1 * (230459600710396113311 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS001G030082P08AtanMagnitude) = N3.frac (24789517930000000000) (230459600710396113311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS001G030082P08AtanReduced = N3.frac (24789517930000000000) (230459600710396113311) := rfl
  have hInt14 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (24789517930000000000 : Int) * 230459600710396113311 = (24789517930000000000 : Int) * 230459600710396113311 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS001G030082P08AtanMagnitude) = q11EdgeS001G030082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS001G030082P08AtanIndex_exact : atIdx q11EdgeS001G030082P08AtanReduced = q11EdgeS001G030082P08AtanIndex := by
  have hBridge1 : q11EdgeS001G030082P08AtanReduced = N3.frac (24789517930000000000) (230459600710396113311) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (230459600710396113311 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 230459600710396113310 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (24789517930000000000 : Int) * 8 < (1 : Int) * 230459600710396113311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 32143457270396113310 rfl
  have hBridge13 : q11EdgeS001G030082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS001G030082P08AtanIndex]
theorem q11EdgeS001G030082P08AtanRatio_exact : (q11EdgeS001G030082P08AtanReduced - (q11EdgeS001G030082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS001G030082P08AtanReduced * ((q11EdgeS001G030082P08AtanIndex : Rat) / 4)) = q11EdgeS001G030082P08AtanRatio := by
  have hBridge1 : q11EdgeS001G030082P08AtanReduced = N3.frac (24789517930000000000) (230459600710396113311) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS001G030082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS001G030082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS001G030082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((24789517930000000000 : Int) * 1 - (0 : Int) * 230459600710396113311) * (230459600710396113311 : Int) = (24789517930000000000 : Int) * 230459600710396113311 * 1 := rfl
  have hBridge16 : (q11EdgeS001G030082P08AtanReduced - ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (24789517930000000000) (230459600710396113311) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (24789517930000000000 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 230459600710396113311 * 1 := rfl
  have hBridge22 : (q11EdgeS001G030082P08AtanReduced * ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS001G030082P08AtanReduced * ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (24789517930000000000 : Int) * 1 * (230459600710396113311 : Int) = (24789517930000000000 : Int) * 230459600710396113311 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P08AtanReduced - ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P08AtanReduced * ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (24789517930000000000) (230459600710396113311) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS001G030082P08AtanRatio = N3.frac (24789517930000000000) (230459600710396113311) := rfl
  have hInt35 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (230459600710396113311 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (24789517930000000000 : Int) * 230459600710396113311 = (24789517930000000000 : Int) * 230459600710396113311 := rfl
  have hBridge38 : ((q11EdgeS001G030082P08AtanReduced - ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS001G030082P08AtanReduced * ((q11EdgeS001G030082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS001G030082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS001G030082P08AtanDown_exact : rdn q11EdgeS001G030082P08AtanRatio = q11EdgeS001G030082P08AtanDown := by
  have hBridge1 : q11EdgeS001G030082P08AtanRatio = N3.frac (24789517930000000000) (230459600710396113311) := rfl
  have hInt2 : 0 < (230459600710396113311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (118269593139 : Int) * 230459600710396113311 ≤ (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1694334861087826771 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 < ((118269593139 : Int)+1) * 230459600710396113311 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 228765265849308286539 rfl
  have hBridge5 : (rdn q11EdgeS001G030082P08AtanRatio) = N3.frac (118269593139) 1099511627776 := root129_rdn_cert (118269593139 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118269593139 : Int) * 1099511627776 = (118269593139 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS001G030082P08AtanRatio) = q11EdgeS001G030082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS001G030082P08AtanUp_exact : rup q11EdgeS001G030082P08AtanRatio = q11EdgeS001G030082P08AtanUp := by
  have hBridge1 : q11EdgeS001G030082P08AtanRatio = N3.frac (24789517930000000000) (230459600710396113311) := rfl
  have hInt2 : 0 < (230459600710396113311 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((118269593140 : Int)-1) * 230459600710396113311 < (24789517930000000000 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1694334861087826770 rfl
  have hInt4 : (24789517930000000000 : Int) * 1099511627776 ≤ (118269593140 : Int) * 230459600710396113311 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 228765265849308286540 rfl
  have hBridge5 : (rup q11EdgeS001G030082P08AtanRatio) = N3.frac (118269593140) 1099511627776 := root129_rup_cert (118269593140 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS001G030082P08AtanUp = N3.frac (29567398285) (274877906944) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (118269593140 : Int) * 274877906944 = (29567398285 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS001G030082P08AtanRatio) = q11EdgeS001G030082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS001G030082P08AtanH0 : Rat := ((990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597 : Rat) / (385 * 2 ^ 400))
def q11EdgeS001G030082P08AtanH1 : Rat := ((816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS001G030082P08AtanH2 : Rat := ((134932879278069463348663221663099320181371759765028997182554995044086625077 : Rat) / (385 * 2 ^ 240))
def q11EdgeS001G030082P08AtanH3 : Rat := ((15933212405899923997414537362482605141576625017335 : Rat) / (77 * 2 ^ 160))
def q11EdgeS001G030082P08AtanH4 : Rat := ((13172294745809539558908047 : Rat) / (99 * 2 ^ 80))
def q11EdgeS001G030082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS001G030082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS001G030082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS001G030082P08AtanP1 : Rat := ((13987696661264595873321 : Rat) / (1 * 2 ^ 80))
def q11EdgeS001G030082P08AtanP2 : Rat := ((195655657887552722548603072338540502679569041 : Rat) / (1 * 2 ^ 160))
def q11EdgeS001G030082P08AtanP3 : Rat := ((2736771992591249210323506419802323289738269289787703012027309455161 : Rat) / (1 * 2 ^ 240))
def q11EdgeS001G030082P08AtanP4 : Rat := ((38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681 : Rat) / (1 * 2 ^ 320))
def q11EdgeS001G030082P08AtanP5 : Rat := ((535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601 : Rat) / (1 * 2 ^ 400))
def q11EdgeS001G030082P08AtanP6 : Rat := ((7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS001G030082P08AtanH6_exact : hsum (-q11EdgeS001G030082P08AtanDown ^ 2) 6 0 = q11EdgeS001G030082P08AtanH6 := by
  have hBridge1 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge8 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (-13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS001G030082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS001G030082P08AtanH5_exact : hsum (-q11EdgeS001G030082P08AtanDown ^ 2) 5 1 = q11EdgeS001G030082P08AtanH5 := by
  have hBridge1 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge8 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (-13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P08AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-13987696661264595873321 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH6)) = q11EdgeS001G030082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P08AtanDown ^ 2) 5 0 q11EdgeS001G030082P08AtanH6 q11EdgeS001G030082P08AtanH5 q11EdgeS001G030082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_4a50981811ce9fb8 : q11EdgeS001G030082P08AtanH4 = N3.frac (13172294745809539558908047) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanH4_exact : hsum (-q11EdgeS001G030082P08AtanDown ^ 2) 4 2 = q11EdgeS001G030082P08AtanH4 := by
  have hBridge1 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge8 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (-13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P08AtanH4 = N3.frac (13172294745809539558908047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a50981811ce9fb8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P08AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13987696661264595873321 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-13987696661264595873321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH5) = N3.frac (-13987696661264595873321) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-13987696661264595873321 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13172294745809539558908047 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH5)) = N3.frac (13172294745809539558908047) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13172294745809539558908047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13172294745809539558908047 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH5)) = q11EdgeS001G030082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P08AtanDown ^ 2) 4 1 q11EdgeS001G030082P08AtanH5 q11EdgeS001G030082P08AtanH4 q11EdgeS001G030082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_4c2dee11a02d9b5c : q11EdgeS001G030082P08AtanH3 = N3.frac (15933212405899923997414537362482605141576625017335) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanH3_exact : hsum (-q11EdgeS001G030082P08AtanDown ^ 2) 3 3 = q11EdgeS001G030082P08AtanH3 := by
  have hBridge1 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge8 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (-13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P08AtanH3 = N3.frac (15933212405899923997414537362482605141576625017335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c2dee11a02d9b5c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P08AtanH4 = N3.frac (13172294745809539558908047) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_4a50981811ce9fb8
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-13987696661264595873321 : Int) * (13172294745809539558908047 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-20472229248572586117999399628072582091233279343 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH4) = N3.frac (-20472229248572586117999399628072582091233279343) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-20472229248572586117999399628072582091233279343 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15933212405899923997414537362482605141576625017335 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH4)) = N3.frac (15933212405899923997414537362482605141576625017335) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15933212405899923997414537362482605141576625017335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15933212405899923997414537362482605141576625017335 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH4)) = q11EdgeS001G030082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P08AtanDown ^ 2) 3 2 q11EdgeS001G030082P08AtanH4 q11EdgeS001G030082P08AtanH3 q11EdgeS001G030082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f2ad616647ed4527 : q11EdgeS001G030082P08AtanH2 = N3.frac (134932879278069463348663221663099320181371759765028997182554995044086625077) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanH2_exact : hsum (-q11EdgeS001G030082P08AtanDown ^ 2) 2 4 = q11EdgeS001G030082P08AtanH2 := by
  have hBridge1 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge8 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (-13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P08AtanH2 = N3.frac (134932879278069463348663221663099320181371759765028997182554995044086625077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2ad616647ed4527
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P08AtanH3 = N3.frac (15933212405899923997414537362482605141576625017335) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_4c2dee11a02d9b5c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-13987696661264595873321 : Int) * (15933212405899923997414537362482605141576625017335 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-222868941973226005850137178821081107468900058878732518561736491089019535 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH3) = N3.frac (-222868941973226005850137178821081107468900058878732518561736491089019535) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-222868941973226005850137178821081107468900058878732518561736491089019535 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (134932879278069463348663221663099320181371759765028997182554995044086625077 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH3)) = N3.frac (134932879278069463348663221663099320181371759765028997182554995044086625077) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (134932879278069463348663221663099320181371759765028997182554995044086625077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (134932879278069463348663221663099320181371759765028997182554995044086625077 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH3)) = q11EdgeS001G030082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P08AtanDown ^ 2) 2 3 q11EdgeS001G030082P08AtanH3 q11EdgeS001G030082P08AtanH2 q11EdgeS001G030082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_99db90a352ffc2d9 : q11EdgeS001G030082P08AtanH1 = N3.frac (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanH1_exact : hsum (-q11EdgeS001G030082P08AtanDown ^ 2) 1 5 = q11EdgeS001G030082P08AtanH1 := by
  have hBridge1 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge8 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (-13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P08AtanH1 = N3.frac (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99db90a352ffc2d9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P08AtanH2 = N3.frac (134932879278069463348663221663099320181371759765028997182554995044086625077) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f2ad616647ed4527
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13987696661264595873321 : Int) * (134932879278069463348663221663099320181371759765028997182554995044086625077 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1887400184972671006040456278128078574066204849127941709349397368891449020764112695356024313870717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH2) = N3.frac (-1887400184972671006040456278128078574066204849127941709349397368891449020764112695356024313870717) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1887400184972671006040456278128078574066204849127941709349397368891449020764112695356024313870717 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH2)) = N3.frac (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH2)) = q11EdgeS001G030082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P08AtanDown ^ 2) 1 4 q11EdgeS001G030082P08AtanH2 q11EdgeS001G030082P08AtanH1 q11EdgeS001G030082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b4cc31429e215feb : q11EdgeS001G030082P08AtanH0 = N3.frac (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanH0_exact : hsum (-q11EdgeS001G030082P08AtanDown ^ 2) 0 6 = q11EdgeS001G030082P08AtanH0 := by
  have hBridge1 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge8 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (-13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS001G030082P08AtanH0 = N3.frac (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4cc31429e215feb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS001G030082P08AtanH1 = N3.frac (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_99db90a352ffc2d9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-13987696661264595873321 : Int) * (816692808274632368703961988040893328399842626559927491301562826904880247363254273672772330528969609 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-3807883755860627300521112121465988410751374236182242165911521127494162682601630734131540168806763098851764244194540967163 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH1) = N3.frac (-3807883755860627300521112121465988410751374236182242165911521127494162682601630734131540168806763098851764244194540967163) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-3807883755860627300521112121465988410751374236182242165911521127494162682601630734131540168806763098851764244194540967163 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH1)) = N3.frac (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS001G030082P08AtanDown ^ 2)) * q11EdgeS001G030082P08AtanH1)) = q11EdgeS001G030082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS001G030082P08AtanDown ^ 2) 0 5 q11EdgeS001G030082P08AtanH1 q11EdgeS001G030082P08AtanH0 q11EdgeS001G030082P08AtanH1_exact hBridge33
theorem q11EdgeS001G030082P08AtanP0_exact : (q11EdgeS001G030082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS001G030082P08AtanP0 := by
  have hBridge1 : q11EdgeS001G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS001G030082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_a8641bd70a4a440b : q11EdgeS001G030082P08AtanP1 = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanP1_exact : (q11EdgeS001G030082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS001G030082P08AtanP1 := by
  have hBridge1 : q11EdgeS001G030082P08AtanP1 = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8641bd70a4a440b
  have hBridge2 : q11EdgeS001G030082P08AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge10 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (13987696661264595873321 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08AtanP0 * (q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (13987696661264595873321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (13987696661264595873321 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P08AtanP0 * (q11EdgeS001G030082P08AtanDown ^ 2)) = q11EdgeS001G030082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08AtanDown ^ 2) 0 q11EdgeS001G030082P08AtanP0 q11EdgeS001G030082P08AtanP1 q11EdgeS001G030082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3565a574717e6cdc : q11EdgeS001G030082P08AtanP2 = N3.frac (195655657887552722548603072338540502679569041) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanP2_exact : (q11EdgeS001G030082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS001G030082P08AtanP2 := by
  have hBridge1 : q11EdgeS001G030082P08AtanP2 = N3.frac (195655657887552722548603072338540502679569041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3565a574717e6cdc
  have hBridge2 : q11EdgeS001G030082P08AtanP1 = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a8641bd70a4a440b
  have hBridge3 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge10 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (13987696661264595873321 : Int) * (13987696661264595873321 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (195655657887552722548603072338540502679569041 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08AtanP1 * (q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (195655657887552722548603072338540502679569041) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (195655657887552722548603072338540502679569041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (195655657887552722548603072338540502679569041 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P08AtanP1 * (q11EdgeS001G030082P08AtanDown ^ 2)) = q11EdgeS001G030082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08AtanDown ^ 2) 1 q11EdgeS001G030082P08AtanP1 q11EdgeS001G030082P08AtanP2 q11EdgeS001G030082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e60616d59ef2eac3 : q11EdgeS001G030082P08AtanP3 = N3.frac (2736771992591249210323506419802323289738269289787703012027309455161) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanP3_exact : (q11EdgeS001G030082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS001G030082P08AtanP3 := by
  have hBridge1 : q11EdgeS001G030082P08AtanP3 = N3.frac (2736771992591249210323506419802323289738269289787703012027309455161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e60616d59ef2eac3
  have hBridge2 : q11EdgeS001G030082P08AtanP2 = N3.frac (195655657887552722548603072338540502679569041) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3565a574717e6cdc
  have hBridge3 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge10 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (195655657887552722548603072338540502679569041 : Int) * (13987696661264595873321 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (2736771992591249210323506419802323289738269289787703012027309455161 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08AtanP2 * (q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (2736771992591249210323506419802323289738269289787703012027309455161) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2736771992591249210323506419802323289738269289787703012027309455161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (2736771992591249210323506419802323289738269289787703012027309455161 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P08AtanP2 * (q11EdgeS001G030082P08AtanDown ^ 2)) = q11EdgeS001G030082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08AtanDown ^ 2) 2 q11EdgeS001G030082P08AtanP2 q11EdgeS001G030082P08AtanP3 q11EdgeS001G030082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a17dbdceabdb9112 : q11EdgeS001G030082P08AtanP4 = N3.frac (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanP4_exact : (q11EdgeS001G030082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS001G030082P08AtanP4 := by
  have hBridge1 : q11EdgeS001G030082P08AtanP4 = N3.frac (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a17dbdceabdb9112
  have hBridge2 : q11EdgeS001G030082P08AtanP3 = N3.frac (2736771992591249210323506419802323289738269289787703012027309455161) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e60616d59ef2eac3
  have hBridge3 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge10 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2736771992591249210323506419802323289738269289787703012027309455161 : Int) * (13987696661264595873321 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08AtanP3 * (q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P08AtanP3 * (q11EdgeS001G030082P08AtanDown ^ 2)) = q11EdgeS001G030082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08AtanDown ^ 2) 3 q11EdgeS001G030082P08AtanP3 q11EdgeS001G030082P08AtanP4 q11EdgeS001G030082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_0257aba81cefc64e : q11EdgeS001G030082P08AtanP5 = N3.frac (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanP5_exact : (q11EdgeS001G030082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS001G030082P08AtanP5 := by
  have hBridge1 : q11EdgeS001G030082P08AtanP5 = N3.frac (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0257aba81cefc64e
  have hBridge2 : q11EdgeS001G030082P08AtanP4 = N3.frac (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a17dbdceabdb9112
  have hBridge3 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge10 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (38281136463411071892521132404668921549997070687715369900440491011923197029411245485659681 : Int) * (13987696661264595873321 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08AtanP4 * (q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P08AtanP4 * (q11EdgeS001G030082P08AtanDown ^ 2)) = q11EdgeS001G030082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08AtanDown ^ 2) 4 q11EdgeS001G030082P08AtanP4 q11EdgeS001G030082P08AtanP5 q11EdgeS001G030082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_893f9db2baa89c30 : q11EdgeS001G030082P08AtanP6 = N3.frac (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanP6_exact : (q11EdgeS001G030082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS001G030082P08AtanP6 := by
  have hBridge1 : q11EdgeS001G030082P08AtanP6 = N3.frac (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_893f9db2baa89c30
  have hBridge2 : q11EdgeS001G030082P08AtanP5 = N3.frac (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_0257aba81cefc64e
  have hBridge3 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (118269593139 : Int) * (118269593139 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (13987696661264595873321 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS001G030082P08AtanDown ^ 2) = (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanDown) := pow_two q11EdgeS001G030082P08AtanDown
  have hBridge10 : (q11EdgeS001G030082P08AtanDown ^ 2) = N3.frac (13987696661264595873321) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (535464924698669429715705424538748720052426216293725965158379176921760222818630666617388664727761583075993270601 : Int) * (13987696661264595873321 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS001G030082P08AtanP5 * (q11EdgeS001G030082P08AtanDown ^ 2)) = N3.frac (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS001G030082P08AtanP5 * (q11EdgeS001G030082P08AtanDown ^ 2)) = q11EdgeS001G030082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS001G030082P08AtanDown ^ 2) 5 q11EdgeS001G030082P08AtanP5 q11EdgeS001G030082P08AtanP6 q11EdgeS001G030082P08AtanP5_exact hBridge19
def q11EdgeS001G030082P08AtanSeries : QI := ⟨((1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Rat) / (5005 * 2 ^ 520)), ((1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G030082P08AtanShifted : QI := ⟨((1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Rat) / (5005 * 2 ^ 520)), ((1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Rat) / (5005 * 2 ^ 520))⟩
def q11EdgeS001G030082P08AtanPositive : QI := ⟨((479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673 : Rat) / (95462799072265625 * 2 ^ 520)), ((479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111 : Rat) / (95462799072265625 * 2 ^ 520))⟩
def q11EdgeS001G030082P08AtanValue : QI := ⟨((50290382269 : Rat) / 34359738368), ((804646116305 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_eddd0fd2b6e4020a : q11EdgeS001G030082P08AtanSeries.lo = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_aa32b82af70346af : q11EdgeS001G030082P08AtanSeries.hi = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanSeries_exact : atser q11EdgeS001G030082P08AtanRatio = q11EdgeS001G030082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS001G030082P08AtanRatio q11EdgeS001G030082P08AtanDown q11EdgeS001G030082P08AtanUp q11EdgeS001G030082P08AtanH0 q11EdgeS001G030082P08AtanP6 q11EdgeS001G030082P08AtanSeries
    q11EdgeS001G030082P08AtanDown_exact q11EdgeS001G030082P08AtanUp_exact q11EdgeS001G030082P08AtanH0_exact q11EdgeS001G030082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P08AtanDown = N3.frac (118269593139) (1099511627776) := rfl
  have hBridge5 : q11EdgeS001G030082P08AtanUp = N3.frac (29567398285) (274877906944) := rfl
  have hBridge6 : q11EdgeS001G030082P08AtanH0 = N3.frac (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b4cc31429e215feb
  have hBridge7 : q11EdgeS001G030082P08AtanP6 = N3.frac (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_893f9db2baa89c30
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (118269593139 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 118269593139 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS001G030082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (118269593139 : Int) * (990358319307599179717007769099693583206185356003068810273892331140655171793882229198281920844046302003970956965313243982597 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (117129275486333603176020650009922816415364585202702819426514029157897546949958600016563148936044759608487165442660075501509987186601983 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanH0) = N3.frac (117129275486333603176020650009922816415364585202702819426514029157897546949958600016563148936044759608487165442660075501509987186601983) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (118269593139 : Int) * (7489920939431876622560554886602555042150753211787457137700016810804568683361250498681506723574739524304273325231543096205190669535921 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (885829902149884709957482294828562466833022577860500054619182486447316677423516015437322656140677383197368808214185224957332235345932378615646019 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanP6) = N3.frac (885829902149884709957482294828562466833022577860500054619182486447316677423516015437322656140677383197368808214185224957332235345932378615646019) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (885829902149884709957482294828562466833022577860500054619182486447316677423516015437322656140677383197368808214185224957332235345932378615646019 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (885829902149884709957482294828562466833022577860500054619182486447316677423516015437322656140677383197368808214185224957332235345932378615646019 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanP6) / (13 : Rat)) = N3.frac (885829902149884709957482294828562466833022577860500054619182486447316677423516015437322656140677383197368808214185224957332235345932378615646019) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : ((117129275486333603176020650009922816415364585202702819426514029157897546949958600016563148936044759608487165442660075501509987186601983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (885829902149884709957482294828562466833022577860500054619182486447316677423516015437322656140677383197368808214185224957332235345932378615646019 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanH0) - ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanP6) / (13 : Rat))) = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt37 : ((117129275486333603176020650009922816415364585202702819426514029157897546949958600016563148936044759608487165442660075501509987186601983 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (885829902149884709957482294828562466833022577860500054619182486447316677423516015437322656140677383197368808214185224957332235345932378615646019 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1840807869786727122399888859484051591812645219077750543867017523004157014173577626825456805876430199788200896578657130686389830717544907049375191029759515028419 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanH0) + ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanP6) / (13 : Rat))) = N3.frac (1840807869786727122399888859484051591812645219077750543867017523004157014173577626825456805876430199788200896578657130686389830717544907049375191029759515028419) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((29567398285 : Int) * 1099511627776 - (118269593139 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS001G030082P08AtanUp - q11EdgeS001G030082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt47 : ((1840807869786727122399888859484051591812645219077750543867017523004157014173577626825456805876430199788200896578657130686389830717544907049375191029759515028419 : Int) * 1099511627776 + (1 : Int) * ((5005 * 2 ^ 520 : Nat) : Int)) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanH0) + ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P08AtanUp - q11EdgeS001G030082P08AtanDown)) = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS001G030082P08AtanSeries.lo = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eddd0fd2b6e4020a
  have hBridge52 : q11EdgeS001G030082P08AtanSeries.hi = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa32b82af70346af
  have hInt53 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt54 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt55 : (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanH0) - ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanP6) / (13 : Rat))) = q11EdgeS001G030082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt58 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt59 : (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanH0) + ((q11EdgeS001G030082P08AtanDown * q11EdgeS001G030082P08AtanP6) / (13 : Rat))) + (q11EdgeS001G030082P08AtanUp - q11EdgeS001G030082P08AtanDown)) = q11EdgeS001G030082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_ae15ac20e7676171 : q11EdgeS001G030082P08AtanShifted.lo = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e6fd0c39b2f38394 : q11EdgeS001G030082P08AtanShifted.hi = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanShifted_exact : atanS q11EdgeS001G030082P08AtanReduced = q11EdgeS001G030082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS001G030082P08AtanReduced q11EdgeS001G030082P08AtanRatio q11EdgeS001G030082P08AtanIndex q11EdgeS001G030082P08AtanSeries q11EdgeS001G030082P08AtanShifted
    q11EdgeS001G030082P08AtanIndex_exact q11EdgeS001G030082P08AtanRatio_exact q11EdgeS001G030082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P08AtanSeries.lo = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_eddd0fd2b6e4020a
  have hBridge5 : q11EdgeS001G030082P08AtanSeries.hi = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_aa32b82af70346af
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt8 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt9 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS001G030082P08AtanSeries.lo) = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt13 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt14 : ((0 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) + (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * 1) * (((5005 * 2 ^ 520 : Nat) : Int) : Int) = (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * 1 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS001G030082P08AtanSeries.hi) = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS001G030082P08AtanShifted.lo = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae15ac20e7676171
  have hBridge17 : q11EdgeS001G030082P08AtanShifted.hi = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6fd0c39b2f38394
  have hInt18 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt19 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt20 : (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS001G030082P08AtanSeries.lo) = q11EdgeS001G030082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt23 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt24 : (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) = (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS001G030082P08AtanSeries.hi) = q11EdgeS001G030082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS001G030082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_83251c6e7fe8f552 : q11EdgeS001G030082P08AtanPositive.lo = N3.frac (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0b115738dfa1f7f4 : q11EdgeS001G030082P08AtanPositive.hi = N3.frac (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS001G030082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS001G030082P08AtanPositive_exact : atanP q11EdgeS001G030082P08AtanMagnitude = q11EdgeS001G030082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS001G030082P08AtanMagnitude q11EdgeS001G030082P08AtanReduced q11EdgeS001G030082P08AtanShifted q11EdgeS001G030082P08AtanPositive
    q11EdgeS001G030082P08AtanReduced_exact q11EdgeS001G030082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P08AtanMagnitude = N3.frac (230459600710396113311) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (1 : Int) * 24789517930000000000 < (230459600710396113311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 205670082780396113310 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS001G030082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS001G030082P08AtanShifted.lo = N3.frac (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_ae15ac20e7676171
  have hBridge24 : q11EdgeS001G030082P08AtanShifted.hi = N3.frac (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299) (((5005 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e6fd0c39b2f38394
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt32 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt33 : ((157079632679489661923 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1840807869802351473894220400602116485947760016438022277571055703614207094756502612378249732805132331834033673894312064476652470865136624167650028897717497359299 : Int) * 100000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673 : Int) * 100000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P08AtanShifted.hi) = N3.frac (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((5005 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 5005 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 5004)
  have hInt42 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt43 : ((314159265358979323847 : Int) * ((5005 * 2 ^ 520 : Nat) : Int) - (1840807869786045033375233448257384330445627225978289116482064937962100243659013192983840698544543461342972574993595156704064908094327761228158823098225467593789 : Int) * 200000000000000000000) * (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) = (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111 : Int) * 200000000000000000000 * ((5005 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P08AtanShifted.lo) = N3.frac (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS001G030082P08AtanPositive.lo = N3.frac (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83251c6e7fe8f552
  have hBridge46 : q11EdgeS001G030082P08AtanPositive.hi = N3.frac (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b115738dfa1f7f4
  have hInt47 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt48 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt49 : (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS001G030082P08AtanShifted.hi) = q11EdgeS001G030082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt52 : (((95462799072265625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt53 : (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) = (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS001G030082P08AtanShifted.lo) = q11EdgeS001G030082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS001G030082P08AtanValue_exact : atanI q11EdgeS001G030082P08AtanArgument = q11EdgeS001G030082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS001G030082P08AtanArgument q11EdgeS001G030082P08AtanMagnitude q11EdgeS001G030082P08AtanPositive q11EdgeS001G030082P08AtanValue
    q11EdgeS001G030082P08AtanMagnitude_exact q11EdgeS001G030082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P08AtanArgument = N3.frac (230459600710396113311) (24789517930000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (24789517930000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24789517929999999999 rfl
  have hInt7 : (0 : Int) * 24789517930000000000 ≤ (230459600710396113311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230459600710396113311 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS001G030082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS001G030082P08AtanPositive.lo = N3.frac (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_83251c6e7fe8f552
  have hBridge10 : q11EdgeS001G030082P08AtanPositive.hi = N3.frac (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111) (((95462799072265625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0b115738dfa1f7f4
  have hInt11 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt12 : (1609292232608 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) ≤ (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 270894393259034198898120528959926698996763896493985902145586124712187810130758005690244257075553779911312204476067037544216917965042974774770919050371823608901416527748661248 rfl
  have hInt13 : (479586553561742098116101947178113369730213015397543669224840569129949777810531729993720517279110759752524976369913820654451863735014196606163750093212178464398484615602593673 : Int) * 1099511627776 < ((1609292232608 : Int)+1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 56772006591369602290199759692515976140121972314924883281691341234235182889349917253571079166269226219491552605101725563805729415200153069867266561324713991098583472251338751 rfl
  have hBridge14 : (rdn q11EdgeS001G030082P08AtanPositive.lo) = N3.frac (1609292232608) 1099511627776 := root129_rdn_cert (1609292232608 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((95462799072265625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 95462799072265625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 95462799072265624)
  have hInt16 : ((1609292232610 : Int)-1) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) < (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 285198838682740731881493365740911500119448346417493464574867948587328657002666800223917373390172321314868992288702131453129522304931048906915743102142570687319828135344603135 rfl
  have hInt17 : (479586553562053118788039560342387898415989608113917858481891552079114167612177726915783737176244625907066843176029798092267357945583478511827825843073676043424036078329045111 : Int) * 1099511627776 ≤ (1609292232610 : Int) * ((95462799072265625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 42467561167663069306826922911531175017437522391417320852409517359094336017441122719897962851650684815934764792466631654893125075312078937722442509553966912680171864655396864 rfl
  have hBridge18 : (rup q11EdgeS001G030082P08AtanPositive.hi) = N3.frac (1609292232610) 1099511627776 := root129_rup_cert (1609292232610 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS001G030082P08AtanValue.lo = N3.frac (50290382269) (34359738368) := rfl
  have hBridge20 : q11EdgeS001G030082P08AtanValue.hi = N3.frac (804646116305) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1609292232608 : Int) * 34359738368 = (50290382269 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS001G030082P08AtanPositive.lo) = q11EdgeS001G030082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1609292232610 : Int) * 549755813888 = (804646116305 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS001G030082P08AtanPositive.hi) = q11EdgeS001G030082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS001G030082P08 : EV := ⟨⟨((-110216259177 : Rat) / 137438953472), ((-220432517839 : Rat) / 274877906944)⟩, ⟨((79486377851 : Rat) / 549755813888), ((79486378747 : Rat) / 549755813888)⟩, ⟨((50290382269 : Rat) / 34359738368), ((804646116305 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS001G030082P08AtU_exact : edge q11EdgeS001G030082P08U q11EdgeS001G030082Y = q11EdgeS001G030082P08 := by
  refine q11Edge082_exact q11EdgeS001G030082P08U q11EdgeS001G030082Y q11EdgeS001G030082P08LogArgument q11EdgeS001G030082P08AtanArgument q11EdgeS001G030082P08LogValue q11EdgeS001G030082P08AtanValue q11EdgeS001G030082P08
    q11EdgeS001G030082P08LogArgument_exact q11EdgeS001G030082P08AtanArgument_exact q11EdgeS001G030082P08LogValue_exact q11EdgeS001G030082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS001G030082P08U = N3.frac (230459600710396113311) (200585915790318445000) := rfl
  have hBridge5 : q11EdgeS001G030082Y = N3.frac (4957903586000000) (40117183158063689) := rfl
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
  have hInt17 : 0 < (200585915790318445000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 200585915790318444999 rfl
  have hInt18 : (0 : Int) * 200585915790318445000 ≤ (230459600710396113311 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 230459600710396113311 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS001G030082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (40117183158063689 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 40117183158063688 rfl
  have hInt22 : (0 : Int) * 40117183158063689 ≤ (4957903586000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 4957903586000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS001G030082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS001G030082P08LogValue.lo = N3.frac (79486377851) (274877906944) := rfl
  have hBridge25 : q11EdgeS001G030082P08LogValue.hi = N3.frac (79486378747) (274877906944) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (79486377851 : Int) * (549755813888 : Int) = (79486377851 : Int) * 2 * 274877906944 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.lo) = N3.frac (79486377851) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (79486378747 : Int) * (549755813888 : Int) = (79486378747 : Int) * 2 * 274877906944 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.hi) = N3.frac (79486378747) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS001G030082P08AtanValue.lo = N3.frac (50290382269) (34359738368) := rfl
  have hBridge37 : q11EdgeS001G030082P08AtanValue.hi = N3.frac (804646116305) (549755813888) := rfl
  have hInt38 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((79486377851 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470269436037 : Int) * 549755813888 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.lo) - (1 : Rat)) = N3.frac (-470269436037) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (230459600710396113311 : Int) * (-470269436037 : Int) * (110273273389776347481673564160000 : Int) = (-108378106455390184769640718788507 : Int) * 200585915790318445000 * 549755813888 := rfl
  have hBridge47 : (q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.lo) - (1 : Rat))) = N3.frac (-108378106455390184769640718788507) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (10768874354470346433757184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (4957903586000000 : Int) * (50290382269 : Int) * (10768874354470346433757184 : Int) = (1947928645256139973703125 : Int) * 40117183158063689 * 34359738368 := rfl
  have hBridge52 : (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.lo) = N3.frac (1947928645256139973703125) (10768874354470346433757184) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (10768874354470346433757184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-108378106455390184769640718788507 : Int) * 10768874354470346433757184 + (1947928645256139973703125 : Int) * 110273273389776347481673564160000) * (110273273389776347481673564160000 : Int) = (-88431317127967311438920718788507 : Int) * 110273273389776347481673564160000 * 10768874354470346433757184 := rfl
  have hBridge57 : ((q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.lo)) = N3.frac (-88431317127967311438920718788507) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((79486378747 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-470269435141 : Int) * 549755813888 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.hi) - (1 : Rat)) = N3.frac (-470269435141) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (200585915790318445000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (230459600710396113311 : Int) * (-470269435141 : Int) * (110273273389776347481673564160000 : Int) = (-108378106248898382533125801261851 : Int) * 200585915790318445000 * 549755813888 := rfl
  have hBridge67 : (q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.hi) - (1 : Rat))) = N3.frac (-108378106248898382533125801261851) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (40117183158063689 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (4957903586000000 : Int) * (804646116305 : Int) * (172301989671525542940114944 : Int) = (31166858324136973201015625 : Int) * 40117183158063689 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.hi) = N3.frac (31166858324136973201015625) (172301989671525542940114944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (172301989671525542940114944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (110273273389776347481673564160000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-108378106248898382533125801261851 : Int) * 172301989671525542940114944 + (31166858324136973201015625 : Int) * 110273273389776347481673564160000) * (110273273389776347481673564160000 : Int) = (-88431316921450719684475801261851 : Int) * 110273273389776347481673564160000 * 172301989671525542940114944 := rfl
  have hBridge77 : ((q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.hi)) = N3.frac (-88431316921450719684475801261851) (110273273389776347481673564160000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (110273273389776347481673564160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-881730073416 : Int) * 110273273389776347481673564160000 ≤ (-88431317127967311438920718788507 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 43130154510294125579908119789568 rfl
  have hInt80 : (-88431317127967311438920718788507 : Int) * 1099511627776 < ((-881730073416 : Int)+1) * 110273273389776347481673564160000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 67143118879482221901765444370431 rfl
  have hBridge81 : (rdn ((q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.lo))) = N3.frac (-881730073416) 1099511627776 := root129_rdn_cert (-881730073416 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (110273273389776347481673564160000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-881730071356 : Int)-1) * 110273273389776347481673564160000 < (-88431316921450719684475801261851 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 57854207642185613877649944346623 rfl
  have hInt84 : (-88431316921450719684475801261851 : Int) * 1099511627776 ≤ (-881730071356 : Int) * 110273273389776347481673564160000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 52419065747590733604023619813376 rfl
  have hBridge85 : (rup ((q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.hi))) = N3.frac (-881730071356) 1099511627776 := root129_rup_cert (-881730071356 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS001G030082P08.g.lo = N3.frac (-110216259177) (137438953472) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-881730073416 : Int) * 137438953472 = (-110216259177 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.lo))) = q11EdgeS001G030082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS001G030082P08.g.hi = N3.frac (-220432517839) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-881730071356 : Int) * 274877906944 = (-220432517839 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS001G030082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS001G030082Y * q11EdgeS001G030082P08AtanValue.hi))) = q11EdgeS001G030082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS001G030082P08.l.lo = N3.frac (79486377851) (549755813888) := rfl
  have hInt97 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (79486377851 : Int) * 549755813888 = (79486377851 : Int) * 549755813888 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.lo) = q11EdgeS001G030082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS001G030082P08.l.hi = N3.frac (79486378747) (549755813888) := rfl
  have hInt102 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (79486378747 : Int) * 549755813888 = (79486378747 : Int) * 549755813888 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS001G030082P08LogValue.hi) = q11EdgeS001G030082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS001G030082P08.a.lo = N3.frac (50290382269) (34359738368) := rfl
  have hInt107 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (34359738368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (50290382269 : Int) * 34359738368 = (50290382269 : Int) * 34359738368 := rfl
  have hBridge110 : q11EdgeS001G030082P08AtanValue.lo = q11EdgeS001G030082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS001G030082P08.a.hi = N3.frac (804646116305) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (804646116305 : Int) * 549755813888 = (804646116305 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS001G030082P08AtanValue.hi = q11EdgeS001G030082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS001G030082P08_exact : edge (q11EdgeS001G030082X - pinnedEdge 8) q11EdgeS001G030082Y = q11EdgeS001G030082P08 := by
  rw [q11EdgeS001G030082P08U_exact]
  exact q11EdgeS001G030082P08AtU_exact

end Li2Lean.P0.Q11Data
end
