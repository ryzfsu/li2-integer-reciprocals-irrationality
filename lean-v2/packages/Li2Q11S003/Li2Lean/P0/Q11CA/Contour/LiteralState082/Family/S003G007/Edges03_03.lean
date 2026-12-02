/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G007.Coordinates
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
def q11EdgeS003G007082P03U : Rat := ((2217423922827769012479 : Rat) / 1262030543307831511250)
def q11EdgeS003G007082P03LogArgument : Rat := ((4995830568729640740190360033296458857725441 : Rat) / 1592721092241860387685456456818458876562500)
def q11EdgeS003G007082P03AtanArgument : Rat := ((739141307609256337493 : Rat) / 93607760362500000000)
theorem q11EdgeS003G007082P03U_exact : q11EdgeS003G007082X - pinnedEdge 3 = q11EdgeS003G007082P03U := by
  have hBridge1 : q11EdgeS003G007082X = N3.frac (12024772049580654828041) (5048122173231326045000) := rfl
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5048122173231326045000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12024772049580654828041 : Int) * 32 - (20 : Int) * 5048122173231326045000) * (1262030543307831511250 : Int) = (2217423922827769012479 : Int) * 5048122173231326045000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G007082X - pinnedEdge 3) = N3.frac (2217423922827769012479) (1262030543307831511250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G007082P03U = N3.frac (2217423922827769012479) (1262030543307831511250) := rfl
  have hInt9 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (2217423922827769012479 : Int) * 1262030543307831511250 = (2217423922827769012479 : Int) * 1262030543307831511250 := rfl
  have hBridge12 : (q11EdgeS003G007082X - pinnedEdge 3) = q11EdgeS003G007082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G007082P03LogArgument_exact : q11EdgeS003G007082P03U ^ 2 + q11EdgeS003G007082Y ^ 2 = q11EdgeS003G007082P03LogArgument := by
  have hBridge1 : q11EdgeS003G007082P03U = N3.frac (2217423922827769012479) (1262030543307831511250) := rfl
  have hInt2 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2217423922827769012479 : Int) * (2217423922827769012479 : Int) * (1592721092241860387685456456818458876562500 : Int) = (4916968853528891705007703783296458857725441 : Int) * 1262030543307831511250 * 1262030543307831511250 := rfl
  have hBridge6 : (q11EdgeS003G007082P03U * q11EdgeS003G007082P03U) = N3.frac (4916968853528891705007703783296458857725441) (1592721092241860387685456456818458876562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03U ^ 2) = (q11EdgeS003G007082P03U * q11EdgeS003G007082P03U) := pow_two q11EdgeS003G007082P03U
  have hBridge8 : (q11EdgeS003G007082P03U ^ 2) = N3.frac (4916968853528891705007703783296458857725441) (1592721092241860387685456456818458876562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt10 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (224658624870000000 : Int) * (224658624870000000 : Int) * (1019341499034790648118692132363813681 : Int) = (50471497728479382516900000000000000 : Int) * 1009624434646265209 * 1009624434646265209 := rfl
  have hBridge14 : (q11EdgeS003G007082Y * q11EdgeS003G007082Y) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G007082Y ^ 2) = (q11EdgeS003G007082Y * q11EdgeS003G007082Y) := pow_two q11EdgeS003G007082Y
  have hBridge16 : (q11EdgeS003G007082Y ^ 2) = N3.frac (50471497728479382516900000000000000) (1019341499034790648118692132363813681) := hBridge15.trans hBridge14
  have hInt17 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1019341499034790648118692132363813681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((4916968853528891705007703783296458857725441 : Int) * 1019341499034790648118692132363813681 + (50471497728479382516900000000000000 : Int) * 1592721092241860387685456456818458876562500) * (1592721092241860387685456456818458876562500 : Int) = (4995830568729640740190360033296458857725441 : Int) * 1592721092241860387685456456818458876562500 * 1019341499034790648118692132363813681 := rfl
  have hBridge21 : ((q11EdgeS003G007082P03U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = N3.frac (4995830568729640740190360033296458857725441) (1592721092241860387685456456818458876562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G007082P03LogArgument = N3.frac (4995830568729640740190360033296458857725441) (1592721092241860387685456456818458876562500) := rfl
  have hInt23 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (4995830568729640740190360033296458857725441 : Int) * 1592721092241860387685456456818458876562500 = (4995830568729640740190360033296458857725441 : Int) * 1592721092241860387685456456818458876562500 := rfl
  have hBridge26 : ((q11EdgeS003G007082P03U ^ 2) + (q11EdgeS003G007082Y ^ 2)) = q11EdgeS003G007082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G007082P03AtanArgument_exact : q11EdgeS003G007082P03U / q11EdgeS003G007082Y = q11EdgeS003G007082P03AtanArgument := by
  have hBridge1 : q11EdgeS003G007082P03U = N3.frac (2217423922827769012479) (1262030543307831511250) := rfl
  have hBridge2 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
  have hInt3 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (93607760362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (224658624870000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (2217423922827769012479 : Int) * 1009624434646265209 * (93607760362500000000 : Int) = (739141307609256337493 : Int) * 1262030543307831511250 * (224658624870000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G007082P03U / q11EdgeS003G007082Y) = N3.frac (739141307609256337493) (93607760362500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G007082P03AtanArgument = N3.frac (739141307609256337493) (93607760362500000000) := rfl
  have hInt10 : (93607760362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (93607760362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (739141307609256337493 : Int) * 93607760362500000000 = (739141307609256337493 : Int) * 93607760362500000000 := rfl
  have hBridge13 : (q11EdgeS003G007082P03U / q11EdgeS003G007082Y) = q11EdgeS003G007082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G007082P03LogK : Int := 2
def q11EdgeS003G007082P03LogDown : Rat := ((431099787925 : Rat) / 549755813888)
def q11EdgeS003G007082P03LogUp : Rat := ((862199575851 : Rat) / 1099511627776)
def q11EdgeS003G007082P03LogY : Rat := ((-118656025963 : Rat) / 980855601813)
theorem q11EdgeS003G007082P03LogK_exact : logRed q11EdgeS003G007082P03LogArgument = q11EdgeS003G007082P03LogK := by
  have hBridge1 : q11EdgeS003G007082P03LogArgument = N3.frac (4995830568729640740190360033296458857725441) (1592721092241860387685456456818458876562500) := rfl
  have hInt2 : (1592721092241860387685456456818458876562500 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-636494187727454762653981986543456976718339 : Int) * 4995830568729640740190360033296458857725441 + (1996468267643619839216816590082555577749233 : Int) * 1592721092241860387685456456818458876562500 = 1 := rfl
  have hBridge4 : q11EdgeS003G007082P03LogArgument.num = (4995830568729640740190360033296458857725441 : Int) ∧ q11EdgeS003G007082P03LogArgument.den = (1592721092241860387685456456818458876562500 : Nat) := N3.canonical hInt2 (-636494187727454762653981986543456976718339) (1996468267643619839216816590082555577749233) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4995830568729640740190360033296458857725441 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (4995830568729640740190360033296458857725441 : Nat) < 2 ^ (141 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 4995830568729640740190360033296458857725441 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 140 ≤ 1592721092241860387685456456818458876562500 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (1592721092241860387685456456818458876562500 : Nat) < 2 ^ (140 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 1592721092241860387685456456818458876562500 = 140 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (3185442184483720775370912913636917753125000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (4995830568729640740190360033296458857725441 : Int) * 1 * (3185442184483720775370912913636917753125000 : Int) = (4995830568729640740190360033296458857725441 : Int) * 1592721092241860387685456456818458876562500 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS003G007082P03LogArgument / pow2z (1 : Int)) = N3.frac (4995830568729640740190360033296458857725441) (3185442184483720775370912913636917753125000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt40 : 0 < (3185442184483720775370912913636917753125000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3185442184483720775370912913636917753124999 rfl
  have hInt41 : (4 : Int) * 3185442184483720775370912913636917753125000 < (4995830568729640740190360033296458857725441 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2245722968254039119087428445341705560676322 rfl
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS003G007082P03LogArgument / pow2z (1 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 140 = 1 := rfl
  have he : (Nat.log2 q11EdgeS003G007082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G007082P03LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4995830568729640740190360033296458857725441 : Int) - (Nat.log2 1592721092241860387685456456818458876562500 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS003G007082P03LogArgument (1) he hBridge42
theorem q11EdgeS003G007082P03LogDown_exact : rdn (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK) = q11EdgeS003G007082P03LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogArgument = N3.frac (4995830568729640740190360033296458857725441) (1592721092241860387685456456818458876562500) := rfl
  have hInt10 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4995830568729640740190360033296458857725441 : Int) * 1 * (6370884368967441550741825827273835506250000 : Int) = (4995830568729640740190360033296458857725441 : Int) * 1592721092241860387685456456818458876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK) = N3.frac (4995830568729640740190360033296458857725441) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6370884368967441550741825827273835506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (862199575850 : Int) * 6370884368967441550741825827273835506250000 ≤ (4995830568729640740190360033296458857725441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3904127197119783183206702542893202734949216 rfl
  have hInt18 : (4995830568729640740190360033296458857725441 : Int) * 1099511627776 < ((862199575850 : Int)+1) * 6370884368967441550741825827273835506250000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2466757171847658367535123284380632771300783 rfl
  have hBridge19 : (rdn (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK)) = N3.frac (862199575850) 1099511627776 := root129_rdn_cert (862199575850 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P03LogDown = N3.frac (431099787925) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862199575850 : Int) * 549755813888 = (431099787925 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK)) = q11EdgeS003G007082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P03LogUp_exact : rup (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK) = q11EdgeS003G007082P03LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G007082P03LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G007082P03LogK]
  have hBridge8 : pow2z q11EdgeS003G007082P03LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogArgument = N3.frac (4995830568729640740190360033296458857725441) (1592721092241860387685456456818458876562500) := rfl
  have hInt10 : (1592721092241860387685456456818458876562500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (6370884368967441550741825827273835506250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4995830568729640740190360033296458857725441 : Int) * 1 * (6370884368967441550741825827273835506250000 : Int) = (4995830568729640740190360033296458857725441 : Int) * 1592721092241860387685456456818458876562500 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK) = N3.frac (4995830568729640740190360033296458857725441) (6370884368967441550741825827273835506250000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6370884368967441550741825827273835506250000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((862199575851 : Int)-1) * 6370884368967441550741825827273835506250000 < (4995830568729640740190360033296458857725441 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3904127197119783183206702542893202734949215 rfl
  have hInt18 : (4995830568729640740190360033296458857725441 : Int) * 1099511627776 ≤ (862199575851 : Int) * 6370884368967441550741825827273835506250000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2466757171847658367535123284380632771300784 rfl
  have hBridge19 : (rup (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK)) = N3.frac (862199575851) 1099511627776 := root129_rup_cert (862199575851 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G007082P03LogUp = N3.frac (862199575851) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (862199575851 : Int) * 1099511627776 = (862199575851 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G007082P03LogArgument / pow2z q11EdgeS003G007082P03LogK)) = q11EdgeS003G007082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G007082P03LogY_exact : logCoordinate q11EdgeS003G007082P03LogDown = q11EdgeS003G007082P03LogY := by
  have hBridge1 : q11EdgeS003G007082P03LogDown = N3.frac (431099787925) (549755813888) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((431099787925 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-118656025963 : Int) * 549755813888 * 1 := rfl
  have hBridge7 : (q11EdgeS003G007082P03LogDown - (1 : Rat)) = N3.frac (-118656025963) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((431099787925 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (980855601813 : Int) * 549755813888 * 1 := rfl
  have hBridge13 : (q11EdgeS003G007082P03LogDown + (1 : Rat)) = N3.frac (980855601813) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-118656025963 : Int) * 549755813888 * (980855601813 : Int) = (-118656025963 : Int) * 549755813888 * (980855601813 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G007082P03LogDown - (1 : Rat)) / (q11EdgeS003G007082P03LogDown + (1 : Rat))) = N3.frac (-118656025963) (980855601813) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G007082P03LogDown = ((q11EdgeS003G007082P03LogDown - (1 : Rat)) / (q11EdgeS003G007082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G007082P03LogDown = N3.frac (-118656025963) (980855601813) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt23 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-118656025963 : Int) * 980855601813 = (-118656025963 : Int) * 980855601813 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G007082P03LogDown = q11EdgeS003G007082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G007082P03LogH0 : Rat := ((318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188 : Rat) / 317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865)
def q11EdgeS003G007082P03LogH1 : Rat := ((110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467 : Rat) / 329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585)
def q11EdgeS003G007082P03LogH2 : Rat := ((69292950519964524883999766838386168724376454626594375855857955467733736288 : Rat) / 342839765981480683921598908080034483165912751769072462689565953287113615465)
def q11EdgeS003G007082P03LogH3 : Rat := ((10298804198671306583691007823340466989056883661831 : Rat) / 71270701284303690684376119644479062519505186535997)
def q11EdgeS003G007082P03LogH4 : Rat := ((1189952011129261740939220 : Rat) / 10582854827687366497756659)
def q11EdgeS003G007082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P03LogP1 : Rat := ((14079252497332130077369 : Rat) / 962077711607942408886969)
def q11EdgeS003G007082P03LogP2 : Rat := ((198225350883633021451362903269079137925962161 : Rat) / 925593523172775203693196359019208604149418006961)
def q11EdgeS003G007082P03LogP3 : Rat := ((2790864766462927974826233927834796313267965873491499651726696434409 : Rat) / 890492898653196581614542618389699956275098056543045357635236242304191209)
def q11EdgeS003G007082P03LogP4 : Rat := ((39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921 : Rat) / 856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521)
def q11EdgeS003G007082P03LogP5 : Rat := ((553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849 : Rat) / 824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849)
def q11EdgeS003G007082P03LogP6 : Rat := ((7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281 : Rat) / 792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681)
theorem q11EdgeS003G007082P03LogH6_exact : hsum (q11EdgeS003G007082P03LogY ^ 2) 6 0 = q11EdgeS003G007082P03LogH6 := by
  have hBridge1 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt2 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge6 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge8 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G007082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G007082P03LogH5_exact : hsum (q11EdgeS003G007082P03LogY ^ 2) 5 1 = q11EdgeS003G007082P03LogH5 := by
  have hBridge1 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt2 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge6 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge8 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P03LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14079252497332130077369 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 962077711607942408886969 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH6)) = q11EdgeS003G007082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 5 0 q11EdgeS003G007082P03LogH6 q11EdgeS003G007082P03LogH5 q11EdgeS003G007082P03LogH6_exact hBridge32
theorem q11EdgeS003G007082P03LogH4_exact : hsum (q11EdgeS003G007082P03LogY ^ 2) 4 2 = q11EdgeS003G007082P03LogH4 := by
  have hBridge1 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt2 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge6 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge8 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogH4 = N3.frac (1189952011129261740939220) (10582854827687366497756659) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P03LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10582854827687366497756659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14079252497332130077369 : Int) * (1 : Int) * (10582854827687366497756659 : Int) = (14079252497332130077369 : Int) * 962077711607942408886969 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH5) = N3.frac (14079252497332130077369) (10582854827687366497756659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10582854827687366497756659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (10582854827687366497756659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10582854827687366497756659 + (14079252497332130077369 : Int) * 9) * (10582854827687366497756659 : Int) = (1189952011129261740939220 : Int) * 9 * 10582854827687366497756659 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH5)) = N3.frac (1189952011129261740939220) (10582854827687366497756659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (10582854827687366497756659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10582854827687366497756659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1189952011129261740939220 : Int) * 10582854827687366497756659 = (1189952011129261740939220 : Int) * 10582854827687366497756659 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH5)) = q11EdgeS003G007082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 4 1 q11EdgeS003G007082P03LogH5 q11EdgeS003G007082P03LogH4 q11EdgeS003G007082P03LogH5_exact hBridge32
theorem q11EdgeS003G007082P03LogH3_exact : hsum (q11EdgeS003G007082P03LogY ^ 2) 3 3 = q11EdgeS003G007082P03LogH3 := by
  have hBridge1 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt2 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge6 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge8 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogH3 = N3.frac (10298804198671306583691007823340466989056883661831) (71270701284303690684376119644479062519505186535997) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P03LogH4 = N3.frac (1189952011129261740939220) (10582854827687366497756659) := rfl
  have hInt19 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10582854827687366497756659 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (10181528754900527240625159949211294645643598076571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14079252497332130077369 : Int) * (1189952011129261740939220 : Int) * (10181528754900527240625159949211294645643598076571 : Int) = (16753634824397049009406839161310334773326512180 : Int) * 962077711607942408886969 * 10582854827687366497756659 := rfl
  have hBridge23 : ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH4) = N3.frac (16753634824397049009406839161310334773326512180) (10181528754900527240625159949211294645643598076571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10181528754900527240625159949211294645643598076571 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (71270701284303690684376119644479062519505186535997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 10181528754900527240625159949211294645643598076571 + (16753634824397049009406839161310334773326512180 : Int) * 7) * (71270701284303690684376119644479062519505186535997 : Int) = (10298804198671306583691007823340466989056883661831 : Int) * 7 * 10181528754900527240625159949211294645643598076571 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH4)) = N3.frac (10298804198671306583691007823340466989056883661831) (71270701284303690684376119644479062519505186535997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (71270701284303690684376119644479062519505186535997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (71270701284303690684376119644479062519505186535997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (10298804198671306583691007823340466989056883661831 : Int) * 71270701284303690684376119644479062519505186535997 = (10298804198671306583691007823340466989056883661831 : Int) * 71270701284303690684376119644479062519505186535997 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH4)) = q11EdgeS003G007082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 3 2 q11EdgeS003G007082P03LogH4 q11EdgeS003G007082P03LogH3 q11EdgeS003G007082P03LogH4_exact hBridge32
theorem q11EdgeS003G007082P03LogH2_exact : hsum (q11EdgeS003G007082P03LogY ^ 2) 2 4 = q11EdgeS003G007082P03LogH2 := by
  have hBridge1 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt2 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge6 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge8 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogH2 = N3.frac (69292950519964524883999766838386168724376454626594375855857955467733736288) (342839765981480683921598908080034483165912751769072462689565953287113615465) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P03LogH3 = N3.frac (10298804198671306583691007823340466989056883661831) (71270701284303690684376119644479062519505186535997) := rfl
  have hInt19 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (71270701284303690684376119644479062519505186535997 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (68567953196296136784319781616006896633182550353814492537913190657422723093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14079252497332130077369 : Int) * (10298804198671306583691007823340466989056883661831 : Int) * (68567953196296136784319781616006896633182550353814492537913190657422723093 : Int) = (144999464733677619935997044475854418238780854555976663588952962062202639 : Int) * 962077711607942408886969 * 71270701284303690684376119644479062519505186535997 := rfl
  have hBridge23 : ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH3) = N3.frac (144999464733677619935997044475854418238780854555976663588952962062202639) (68567953196296136784319781616006896633182550353814492537913190657422723093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (68567953196296136784319781616006896633182550353814492537913190657422723093 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (342839765981480683921598908080034483165912751769072462689565953287113615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 68567953196296136784319781616006896633182550353814492537913190657422723093 + (144999464733677619935997044475854418238780854555976663588952962062202639 : Int) * 5) * (342839765981480683921598908080034483165912751769072462689565953287113615465 : Int) = (69292950519964524883999766838386168724376454626594375855857955467733736288 : Int) * 5 * 68567953196296136784319781616006896633182550353814492537913190657422723093 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH3)) = N3.frac (69292950519964524883999766838386168724376454626594375855857955467733736288) (342839765981480683921598908080034483165912751769072462689565953287113615465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (342839765981480683921598908080034483165912751769072462689565953287113615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (342839765981480683921598908080034483165912751769072462689565953287113615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (69292950519964524883999766838386168724376454626594375855857955467733736288 : Int) * 342839765981480683921598908080034483165912751769072462689565953287113615465 = (69292950519964524883999766838386168724376454626594375855857955467733736288 : Int) * 342839765981480683921598908080034483165912751769072462689565953287113615465 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH3)) = q11EdgeS003G007082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 2 3 q11EdgeS003G007082P03LogH3 q11EdgeS003G007082P03LogH2 q11EdgeS003G007082P03LogH3_exact hBridge32
theorem q11EdgeS003G007082P03LogH1_exact : hsum (q11EdgeS003G007082P03LogY ^ 2) 1 5 = q11EdgeS003G007082P03LogH1 := by
  have hBridge1 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt2 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge6 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge8 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogH1 = N3.frac (110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467) (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P03LogH2 = N3.frac (69292950519964524883999766838386168724376454626594375855857955467733736288) (342839765981480683921598908080034483165912751769072462689565953287113615465) := rfl
  have hInt19 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (342839765981480683921598908080034483165912751769072462689565953287113615465 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14079252497332130077369 : Int) * (69292950519964524883999766838386168724376454626594375855857955467733736288 : Int) * (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) = (975592946655722258341794459035624429773151662307012708786157339654391377905336073552424882866272 : Int) * 962077711607942408886969 * 342839765981480683921598908080034483165912751769072462689565953287113615465 := rfl
  have hBridge23 : ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH2) = N3.frac (975592946655722258341794459035624429773151662307012708786157339654391377905336073552424882866272) (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 + (975592946655722258341794459035624429773151662307012708786157339654391377905336073552424882866272 : Int) * 3) * (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) = (110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467 : Int) * 3 * 329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH2)) = N3.frac (110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467) (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467 : Int) * 329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 = (110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467 : Int) * 329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH2)) = q11EdgeS003G007082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 1 4 q11EdgeS003G007082P03LogH2 q11EdgeS003G007082P03LogH1 q11EdgeS003G007082P03LogH2_exact hBridge32
theorem q11EdgeS003G007082P03LogH0_exact : hsum (q11EdgeS003G007082P03LogY ^ 2) 0 6 = q11EdgeS003G007082P03LogH0 := by
  have hBridge1 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt2 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge6 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge8 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G007082P03LogH0 = N3.frac (318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188) (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G007082P03LogH1 = N3.frac (110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467) (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585) := rfl
  have hInt19 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (14079252497332130077369 : Int) * (110921758781210868248685953034819172593417436918127346983817209452936560790900799870717763587991467 : Int) * (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) = (1561695449328835245799758842049242294793384406637260732289625177454158996064439879558831004670750016992485355974021810323 : Int) * 962077711607942408886969 * 329838497503665437971032475727350644490932855767461002825093156339846508238986391391496016115375585 := rfl
  have hBridge23 : ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH1) = N3.frac (1561695449328835245799758842049242294793384406637260732289625177454158996064439879558831004670750016992485355974021810323) (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 + (1561695449328835245799758842049242294793384406637260732289625177454158996064439879558831004670750016992485355974021810323 : Int) * 1) * (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) = (318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188 : Int) * 1 * 317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH1)) = N3.frac (318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188) (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188 : Int) * 317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 = (318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188 : Int) * 317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G007082P03LogY ^ 2) * q11EdgeS003G007082P03LogH1)) = q11EdgeS003G007082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 0 5 q11EdgeS003G007082P03LogH1 q11EdgeS003G007082P03LogH0 q11EdgeS003G007082P03LogH1_exact hBridge32
theorem q11EdgeS003G007082P03LogP0_exact : (q11EdgeS003G007082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P03LogP0 := by
  have hBridge1 : q11EdgeS003G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G007082P03LogP1_exact : (q11EdgeS003G007082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P03LogP1 := by
  have hBridge1 : q11EdgeS003G007082P03LogP1 = N3.frac (14079252497332130077369) (962077711607942408886969) := rfl
  have hBridge2 : q11EdgeS003G007082P03LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt4 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge8 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge10 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (14079252497332130077369 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 1 * 962077711607942408886969 := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogP0 * (q11EdgeS003G007082P03LogY ^ 2)) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14079252497332130077369 : Int) * 962077711607942408886969 = (14079252497332130077369 : Int) * 962077711607942408886969 := rfl
  have hBridge19 : (q11EdgeS003G007082P03LogP0 * (q11EdgeS003G007082P03LogY ^ 2)) = q11EdgeS003G007082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 0 q11EdgeS003G007082P03LogP0 q11EdgeS003G007082P03LogP1 q11EdgeS003G007082P03LogP0_exact hBridge19
theorem q11EdgeS003G007082P03LogP2_exact : (q11EdgeS003G007082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P03LogP2 := by
  have hBridge1 : q11EdgeS003G007082P03LogP2 = N3.frac (198225350883633021451362903269079137925962161) (925593523172775203693196359019208604149418006961) := rfl
  have hBridge2 : q11EdgeS003G007082P03LogP1 = N3.frac (14079252497332130077369) (962077711607942408886969) := rfl
  have hBridge3 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt4 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge8 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge10 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge9.trans hBridge8
  have hInt11 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (925593523172775203693196359019208604149418006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14079252497332130077369 : Int) * (14079252497332130077369 : Int) * (925593523172775203693196359019208604149418006961 : Int) = (198225350883633021451362903269079137925962161 : Int) * 962077711607942408886969 * 962077711607942408886969 := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogP1 * (q11EdgeS003G007082P03LogY ^ 2)) = N3.frac (198225350883633021451362903269079137925962161) (925593523172775203693196359019208604149418006961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (925593523172775203693196359019208604149418006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (925593523172775203693196359019208604149418006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (198225350883633021451362903269079137925962161 : Int) * 925593523172775203693196359019208604149418006961 = (198225350883633021451362903269079137925962161 : Int) * 925593523172775203693196359019208604149418006961 := rfl
  have hBridge19 : (q11EdgeS003G007082P03LogP1 * (q11EdgeS003G007082P03LogY ^ 2)) = q11EdgeS003G007082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 1 q11EdgeS003G007082P03LogP1 q11EdgeS003G007082P03LogP2 q11EdgeS003G007082P03LogP1_exact hBridge19
theorem q11EdgeS003G007082P03LogP3_exact : (q11EdgeS003G007082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P03LogP3 := by
  have hBridge1 : q11EdgeS003G007082P03LogP3 = N3.frac (2790864766462927974826233927834796313267965873491499651726696434409) (890492898653196581614542618389699956275098056543045357635236242304191209) := rfl
  have hBridge2 : q11EdgeS003G007082P03LogP2 = N3.frac (198225350883633021451362903269079137925962161) (925593523172775203693196359019208604149418006961) := rfl
  have hBridge3 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt4 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge8 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge10 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge9.trans hBridge8
  have hInt11 : (925593523172775203693196359019208604149418006961 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (890492898653196581614542618389699956275098056543045357635236242304191209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (198225350883633021451362903269079137925962161 : Int) * (14079252497332130077369 : Int) * (890492898653196581614542618389699956275098056543045357635236242304191209 : Int) = (2790864766462927974826233927834796313267965873491499651726696434409 : Int) * 925593523172775203693196359019208604149418006961 * 962077711607942408886969 := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogP2 * (q11EdgeS003G007082P03LogY ^ 2)) = N3.frac (2790864766462927974826233927834796313267965873491499651726696434409) (890492898653196581614542618389699956275098056543045357635236242304191209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (890492898653196581614542618389699956275098056543045357635236242304191209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (890492898653196581614542618389699956275098056543045357635236242304191209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (2790864766462927974826233927834796313267965873491499651726696434409 : Int) * 890492898653196581614542618389699956275098056543045357635236242304191209 = (2790864766462927974826233927834796313267965873491499651726696434409 : Int) * 890492898653196581614542618389699956275098056543045357635236242304191209 := rfl
  have hBridge19 : (q11EdgeS003G007082P03LogP2 * (q11EdgeS003G007082P03LogY ^ 2)) = q11EdgeS003G007082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 2 q11EdgeS003G007082P03LogP2 q11EdgeS003G007082P03LogP3 q11EdgeS003G007082P03LogP2_exact hBridge19
theorem q11EdgeS003G007082P03LogP4_exact : (q11EdgeS003G007082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P03LogP4 := by
  have hBridge1 : q11EdgeS003G007082P03LogP4 = N3.frac (39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921) (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521) := rfl
  have hBridge2 : q11EdgeS003G007082P03LogP3 = N3.frac (2790864766462927974826233927834796313267965873491499651726696434409) (890492898653196581614542618389699956275098056543045357635236242304191209) := rfl
  have hBridge3 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt4 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge8 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge10 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge9.trans hBridge8
  have hInt11 : (890492898653196581614542618389699956275098056543045357635236242304191209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2790864766462927974826233927834796313267965873491499651726696434409 : Int) * (14079252497332130077369 : Int) * (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 : Int) = (39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921 : Int) * 890492898653196581614542618389699956275098056543045357635236242304191209 * 962077711607942408886969 := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogP3 * (q11EdgeS003G007082P03LogY ^ 2)) = N3.frac (39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921) (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921 : Int) * 856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 = (39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921 : Int) * 856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 := rfl
  have hBridge19 : (q11EdgeS003G007082P03LogP3 * (q11EdgeS003G007082P03LogY ^ 2)) = q11EdgeS003G007082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 3 q11EdgeS003G007082P03LogP3 q11EdgeS003G007082P03LogP4 q11EdgeS003G007082P03LogP3_exact hBridge19
theorem q11EdgeS003G007082P03LogP5_exact : (q11EdgeS003G007082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P03LogP5 := by
  have hBridge1 : q11EdgeS003G007082P03LogP5 = N3.frac (553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849) (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849) := rfl
  have hBridge2 : q11EdgeS003G007082P03LogP4 = N3.frac (39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921) (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521) := rfl
  have hBridge3 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt4 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge8 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge10 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge9.trans hBridge8
  have hInt11 : (856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (39293289732939430678315155554323485355847066416642028046639704581205734210476037603789921 : Int) * (14079252497332130077369 : Int) * (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 : Int) = (553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849 : Int) * 856723370139390747976707729161949725950474950045353254091151055428172748672691925692197444455521 * 962077711607942408886969 := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogP4 * (q11EdgeS003G007082P03LogY ^ 2)) = N3.frac (553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849) (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849 : Int) * 824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 = (553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849 : Int) * 824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 := rfl
  have hBridge19 : (q11EdgeS003G007082P03LogP4 * (q11EdgeS003G007082P03LogY ^ 2)) = q11EdgeS003G007082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 4 q11EdgeS003G007082P03LogP4 q11EdgeS003G007082P03LogP5 q11EdgeS003G007082P03LogP4_exact hBridge19
theorem q11EdgeS003G007082P03LogP6_exact : (q11EdgeS003G007082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P03LogP6 := by
  have hBridge1 : q11EdgeS003G007082P03LogP6 = N3.frac (7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281) (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681) := rfl
  have hBridge2 : q11EdgeS003G007082P03LogP5 = N3.frac (553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849) (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849) := rfl
  have hBridge3 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hInt4 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge8 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge10 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge9.trans hBridge8
  have hInt11 : (824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (553220147600882425886510764050131975106875472670323340396287091548590685676586240238456998402350036829352397849 : Int) * (14079252497332130077369 : Int) * (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 : Int) = (7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281 : Int) * 824234459424749271140312431255182637760590255498790021233234575231157717512320708428257495786757750825449360745837005849 * 962077711607942408886969 := rfl
  have hBridge15 : (q11EdgeS003G007082P03LogP5 * (q11EdgeS003G007082P03LogY ^ 2)) = N3.frac (7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281) (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281 : Int) * 792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 = (7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281 : Int) * 792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 := rfl
  have hBridge19 : (q11EdgeS003G007082P03LogP5 * (q11EdgeS003G007082P03LogY ^ 2)) = q11EdgeS003G007082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03LogY ^ 2) 5 q11EdgeS003G007082P03LogP5 q11EdgeS003G007082P03LogP6 q11EdgeS003G007082P03LogP5_exact hBridge19
def q11EdgeS003G007082P03LogPositive : QI := ⟨((157114679147 : Rat) / 137438953472), ((1256917433183 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P03LogPositive_exact : logPos q11EdgeS003G007082P03LogArgument q11EdgeS003G007082P03LogK = q11EdgeS003G007082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G007082P03LogArgument q11EdgeS003G007082P03LogK q11EdgeS003G007082P03LogDown q11EdgeS003G007082P03LogUp q11EdgeS003G007082P03LogY q11EdgeS003G007082P03LogH0 q11EdgeS003G007082P03LogP6 q11EdgeS003G007082P03LogPositive
    q11EdgeS003G007082P03LogDown_exact q11EdgeS003G007082P03LogUp_exact q11EdgeS003G007082P03LogY_exact q11EdgeS003G007082P03LogH0_exact q11EdgeS003G007082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P03LogDown = N3.frac (431099787925) (549755813888) := rfl
  have hBridge5 : q11EdgeS003G007082P03LogUp = N3.frac (862199575851) (1099511627776) := rfl
  have hBridge6 : q11EdgeS003G007082P03LogY = N3.frac (-118656025963) (980855601813) := rfl
  have hBridge7 : q11EdgeS003G007082P03LogH0 = N3.frac (318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188) (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865) := rfl
  have hBridge8 : q11EdgeS003G007082P03LogP6 = N3.frac (7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281) (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (549755813888 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 549755813887 rfl
  have hInt11 : (0 : Int) * 549755813888 < (431099787925 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 431099787924 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G007082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (980855601813 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 980855601812 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-118656025963 : Int) * 1 < (0 : Int) * 980855601813 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 118656025962 rfl
  have hBridge16 : q11EdgeS003G007082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS003G007082P03LogY) = N3.frac (118656025963) (980855601813) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-118656025963) (980855601813))
  have hInt18 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-118656025963 : Int) * (318891962327857304634820044875294557832620632773671418907084936641449880238307912624437966882572484084790489243121269062188 : Int) * (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 : Int) = (-37838452961366254256908407478555776151460038810722244584670119326774087011519904307553646866701454843794304585047269521000487989587044 : Int) * 980855601813 * 317330266878528469389020286033245315537827248367034158174795311463995721242243472744879135877901734067798003887147247251865 := rfl
  have hBridge22 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0) = N3.frac (-37838452961366254256908407478555776151460038810722244584670119326774087011519904307553646866701454843794304585047269521000487989587044) (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-37838452961366254256908407478555776151460038810722244584670119326774087011519904307553646866701454843794304585047269521000487989587044 : Int) * (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 : Int) = (-75676905922732508513816814957111552302920077621444489169340238653548174023039808615107293733402909687588609170094539042000975979174088 : Int) * 1 * 311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) = N3.frac (-75676905922732508513816814957111552302920077621444489169340238653548174023039808615107293733402909687588609170094539042000975979174088) (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (777796523575148483265796163270172194742774576942908690883229126769862075879542327133904479141648876519178641865976720877815256932813317339346977504678087653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (118656025963 : Int) * (7788926144684173504490844793212557672180439977148612480853648939290428362979388367769814918265611310586253737432023490300754039179281 : Int) * (777796523575148483265796163270172194742774576942908690883229126769862075879542327133904479141648876519178641865976720877815256932813317339346977504678087653 : Int) = (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603 : Int) * 980855601813 * 792977602551772238277920924621627850627312811137124123358854342188859556382346138832985129959442384692211165862740526912082351001725447632881681 := rfl
  have hBridge32 : ((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) = N3.frac (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603) (777796523575148483265796163270172194742774576942908690883229126769862075879542327133904479141648876519178641865976720877815256932813317339346977504678087653) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (980855601813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-118656025963 : Int) * (-118656025963 : Int) * (962077711607942408886969 : Int) = (14079252497332130077369 : Int) * 980855601813 * 980855601813 := rfl
  have hBridge37 : (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) = N3.frac (14079252497332130077369) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS003G007082P03LogY ^ 2) = (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogY) := pow_two q11EdgeS003G007082P03LogY
  have hBridge39 : (q11EdgeS003G007082P03LogY ^ 2) = N3.frac (14079252497332130077369) (962077711607942408886969) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 962077711607942408886969 - (14079252497332130077369 : Int) * 1) * (962077711607942408886969 : Int) = (947998459110610278809600 : Int) * 1 * 962077711607942408886969 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2)) = N3.frac (947998459110610278809600) (962077711607942408886969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (777796523575148483265796163270172194742774576942908690883229126769862075879542327133904479141648876519178641865976720877815256932813317339346977504678087653 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (962077711607942408886969 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (766414081684192141249975227621141329705683058195974794278922163134569989178078530120970165249439079905475520334284967941294773419504407660731958752916275200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (947998459110610278809600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603 : Int) * 962077711607942408886969 * (766414081684192141249975227621141329705683058195974794278922163134569989178078530120970165249439079905475520334284967941294773419504407660731958752916275200 : Int) = (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603 : Int) * 777796523575148483265796163270172194742774576942908690883229126769862075879542327133904479141648876519178641865976720877815256932813317339346977504678087653 * (947998459110610278809600 : Int) := rfl
  have hBridge50 : (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))) = N3.frac (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603) (766414081684192141249975227621141329705683058195974794278922163134569989178078530120970165249439079905475520334284967941294773419504407660731958752916275200) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (766414081684192141249975227621141329705683058195974794278922163134569989178078530120970165249439079905475520334284967941294773419504407660731958752916275200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603 : Int) * (383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 : Int) = (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603 : Int) * 1 * 766414081684192141249975227621141329705683058195974794278922163134569989178078530120970165249439079905475520334284967941294773419504407660731958752916275200 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2)))) = N3.frac (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603) (383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge61 : (q11EdgeS003G007082P03LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G007082P03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS003G007082P03LogK : Rat) = N3.frac (2) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS003G007082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((862199575851 : Int) * 549755813888 - (431099787925 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := rfl
  have hBridge71 : (q11EdgeS003G007082P03LogUp - q11EdgeS003G007082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (862199575850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (431099787925 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 549755813888 * (862199575850 : Int) = (1 : Int) * 1099511627776 * (431099787925 : Int) := rfl
  have hBridge77 : ((q11EdgeS003G007082P03LogUp - q11EdgeS003G007082P03LogDown) / q11EdgeS003G007082P03LogDown) = N3.frac (1) (862199575850) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (29506942144841397438124046263413941193668797740545029579738503280680944583356023409657351362103404576360807532869971265739848776650919694938180411987276595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-75676905922732508513816814957111552302920077621444489169340238653548174023039808615107293733402909687588609170094539042000975979174088 : Int) * 383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 - (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603 : Int) * 311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245) * (29506942144841397438124046263413941193668797740545029579738503280680944583356023409657351362103404576360807532869971265739848776650919694938180411987276595200 : Int) = (-7174159020572067113145663489407851434072990416098726921764735268587902439654540950031905880249712264495945205824017830391062851102299110992467732868751354911 : Int) * 311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 * 383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) = N3.frac (-7174159020572067113145663489407851434072990416098726921764735268587902439654540950031905880249712264495945205824017830391062851102299110992467732868751354911) (29506942144841397438124046263413941193668797740545029579738503280680944583356023409657351362103404576360807532869971265739848776650919694938180411987276595200) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS003G007082P03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (29506942144841397438124046263413941193668797740545029579738503280680944583356023409657351362103404576360807532869971265739848776650919694938180411987276595200 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (562800257584407757532578397053030799744964556513691512675066056836718455950851886933466937295978633429733420045279908480450606854456323527110679855104000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-7174159020572067113145663489407851434072990416098726921764735268587902439654540950031905880249712264495945205824017830391062851102299110992467732868751354911 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 29506942144841397438124046263413941193668797740545029579738503280680944583356023409657351362103404576360807532869971265739848776650919694938180411987276595200) * (562800257584407757532578397053030799744964556513691512675066056836718455950851886933466937295978633429733420045279908480450606854456323527110679855104000000000000000000000 : Int) = (643370599531410464254944203638154029504249869851688870528329396300464160587753036521344894377806036859790538195764738165204461137141572194107601701569441599447847937256861 : Int) * 29506942144841397438124046263413941193668797740545029579738503280680944583356023409657351362103404576360807532869971265739848776650919694938180411987276595200 * 500000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) + ((q11EdgeS003G007082P03LogK : Rat) * L2.lo)) = N3.frac (643370599531410464254944203638154029504249869851688870528329396300464160587753036521344894377806036859790538195764738165204461137141572194107601701569441599447847937256861) (562800257584407757532578397053030799744964556513691512675066056836718455950851886933466937295978633429733420045279908480450606854456323527110679855104000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-75676905922732508513816814957111552302920077621444489169340238653548174023039808615107293733402909687588609170094539042000975979174088 : Int) * 383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 + (924203022847534785784062376879232609327877128749308889237596408943732478635073894199955351349429098598988980219639964212752149951333885547672603 : Int) * 311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245) * (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 : Int) = (-2391386340143246615875714377465701942677862864754077947979113899881770864225735382774034833514306380129377708213257842479079432204511759966654104831469924683 : Int) * 311255169892618942810421241071604232497318625463477110726466688874108301240717709417449487835466705456746295646447926538974354961631245 * 383207040842096070624987613810570664852841529097987397139461081567284994589039265060485082624719539952737760167142483970647386709752203830365979376458137600 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) = N3.frac (-2391386340143246615875714377465701942677862864754077947979113899881770864225735382774034833514306380129377708213257842479079432204511759966654104831469924683) (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (862199575850 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-2391386340143246615875714377465701942677862864754077947979113899881770864225735382774034833514306380129377708213257842479079432204511759966654104831469924683 : Int) * 862199575850 + (1 : Int) * 9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400) * (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 : Int) = (-2391386340131838993258970081434462658979633342212585349331158213200045038260101657206111643877903378427103324607211207109516628807802167869008011757662875979 : Int) * 9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 * 862199575850 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) + ((q11EdgeS003G007082P03LogUp - q11EdgeS003G007082P03LogDown) / q11EdgeS003G007082P03LogDown)) = N3.frac (-2391386340131838993258970081434462658979633342212585349331158213200045038260101657206111643877903378427103324607211207109516628807802167869008011757662875979) (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS003G007082P03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (187600085861469252510859465684343599914988185504563837558355352278906151983617295644488979098659544476577806681759969493483535618152107842370226618368000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-2391386340131838993258970081434462658979633342212585349331158213200045038260101657206111643877903378427103324607211207109516628807802167869008011757662875979 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400) * (187600085861469252510859465684343599914988185504563837558355352278906151983617295644488979098659544476577806681759969493483535618152107842370226618368000000000000000000000 : Int) = (214456866511592630270369121507633185285458590561345572225661433393011937247320171268114853135031581378609568937204369370340386910830183729599965561169360517457375149770273 : Int) * 9835647381613799146041348754471313731222932580181676526579501093560314861118674469885783787367801525453602510956657088579949592216973231646060137329092198400 * 250000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) + ((q11EdgeS003G007082P03LogUp - q11EdgeS003G007082P03LogDown) / q11EdgeS003G007082P03LogDown)) + ((q11EdgeS003G007082P03LogK : Rat) * L2.hi)) = N3.frac (214456866511592630270369121507633185285458590561345572225661433393011937247320171268114853135031581378609568937204369370340386910830183729599965561169360517457375149770273) (187600085861469252510859465684343599914988185504563837558355352278906151983617295644488979098659544476577806681759969493483535618152107842370226618368000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (562800257584407757532578397053030799744964556513691512675066056836718455950851886933466937295978633429733420045279908480450606854456323527110679855104000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (1256917433176 : Int) * 562800257584407757532578397053030799744964556513691512675066056836718455950851886933466937295978633429733420045279908480450606854456323527110679855104000000000000000000000 ≤ (643370599531410464254944203638154029504249869851688870528329396300464160587753036521344894377806036859790538195764738165204461137141572194107601701569441599447847937256861 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 216717636162946377358722713319978906180250325465670152782853791459029940901264669324700197866994452771341147474217325400708430205294411454472824377968268313415154334171136 rfl
  have hInt115 : (643370599531410464254944203638154029504249869851688870528329396300464160587753036521344894377806036859790538195764738165204461137141572194107601701569441599447847937256861 : Int) * 1099511627776 < ((1256917433176 : Int)+1) * 562800257584407757532578397053030799744964556513691512675066056836718455950851886933466937295978633429733420045279908480450606854456323527110679855104000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 346082621421461380173855683733051893564714231048021359892212265377688515049587217608766739428984180658392272571062583079742176649161912072637855477135731686584845665828863 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) + ((q11EdgeS003G007082P03LogK : Rat) * L2.lo))) = N3.frac (1256917433176) 1099511627776 := root129_rdn_cert (1256917433176 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (187600085861469252510859465684343599914988185504563837558355352278906151983617295644488979098659544476577806681759969493483535618152107842370226618368000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((1256917433183 : Int)-1) * 187600085861469252510859465684343599914988185504563837558355352278906151983617295644488979098659544476577806681759969493483535618152107842370226618368000000000000000000000 < (214456866511592630270369121507633185285458590561345572225661433393011937247320171268114853135031581378609568937204369370340386910830183729599965561169360517457375149770273 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 180813581613195580531726112653882596495741452379562304381863152283137247952552284646948190356874795770112899174564722774720400770771263376106426679568215620204658685902847 rfl
  have hInt119 : (214456866511592630270369121507633185285458590561345572225661433393011937247320171268114853135031581378609568937204369370340386910830183729599965561169360517457375149770273 : Int) * 1099511627776 ≤ (1256917433183 : Int) * 187600085861469252510859465684343599914988185504563837558355352278906151983617295644488979098659544476577806681759969493483535618152107842370226618368000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6786504248273671979133353030461003419246733125001533176492199995768904031065010997540788741784748706464907507195246718763134847380844466263799938799784379795341314097152 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) + ((q11EdgeS003G007082P03LogUp - q11EdgeS003G007082P03LogDown) / q11EdgeS003G007082P03LogDown)) + ((q11EdgeS003G007082P03LogK : Rat) * L2.hi))) = N3.frac (1256917433183) 1099511627776 := root129_rup_cert (1256917433183 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS003G007082P03LogPositive.lo = N3.frac (157114679147) (137438953472) := rfl
  have hBridge122 : q11EdgeS003G007082P03LogPositive.hi = N3.frac (1256917433183) (1099511627776) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (1256917433176 : Int) * 137438953472 = (157114679147 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) + ((q11EdgeS003G007082P03LogK : Rat) * L2.lo))) = q11EdgeS003G007082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (1256917433183 : Int) * 1099511627776 = (1256917433183 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS003G007082P03LogY * q11EdgeS003G007082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS003G007082P03LogY) * q11EdgeS003G007082P03LogP6) / ((1 : Rat) - (q11EdgeS003G007082P03LogY ^ 2))))) + ((q11EdgeS003G007082P03LogUp - q11EdgeS003G007082P03LogDown) / q11EdgeS003G007082P03LogDown)) + ((q11EdgeS003G007082P03LogK : Rat) * L2.hi))) = q11EdgeS003G007082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS003G007082P03LogValue : QI := ⟨((157114679147 : Rat) / 137438953472), ((1256917433183 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G007082P03LogValue_exact : logI q11EdgeS003G007082P03LogArgument = q11EdgeS003G007082P03LogValue := by
  refine q11LogI082_exact q11EdgeS003G007082P03LogArgument q11EdgeS003G007082P03LogK q11EdgeS003G007082P03LogPositive q11EdgeS003G007082P03LogValue q11EdgeS003G007082P03LogK_exact q11EdgeS003G007082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P03LogArgument = N3.frac (4995830568729640740190360033296458857725441) (1592721092241860387685456456818458876562500) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (1592721092241860387685456456818458876562500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1592721092241860387685456456818458876562499 rfl
  have hInt7 : (0 : Int) * 1592721092241860387685456456818458876562500 < (4995830568729640740190360033296458857725441 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4995830568729640740190360033296458857725440 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G007082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P03LogPositive.lo = N3.frac (157114679147) (137438953472) := rfl
  have hBridge10 : q11EdgeS003G007082P03LogPositive.hi = N3.frac (1256917433183) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G007082P03LogValue.lo = N3.frac (157114679147) (137438953472) := rfl
  have hBridge12 : q11EdgeS003G007082P03LogValue.hi = N3.frac (1256917433183) (1099511627776) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (157114679147 : Int) * 137438953472 = (157114679147 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS003G007082P03LogPositive.lo = q11EdgeS003G007082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1256917433183 : Int) * 1099511627776 = (1256917433183 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G007082P03LogPositive.hi = q11EdgeS003G007082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G007082P03AtanMagnitude : Rat := ((739141307609256337493 : Rat) / 93607760362500000000)
def q11EdgeS003G007082P03AtanReduced : Rat := ((93607760362500000000 : Rat) / 739141307609256337493)
def q11EdgeS003G007082P03AtanRatio : Rat := ((-364710266159256337493 : Rat) / 3050172990799525349972)
def q11EdgeS003G007082P03AtanDown : Rat := ((-131468995241 : Rat) / 1099511627776)
def q11EdgeS003G007082P03AtanUp : Rat := ((-16433624405 : Rat) / 137438953472)
def q11EdgeS003G007082P03AtanIndex : Nat := 1
theorem q11EdgeS003G007082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G007082P03AtanArgument = q11EdgeS003G007082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS003G007082P03AtanArgument = N3.frac (739141307609256337493) (93607760362500000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93607760362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93607760362499999999 rfl
  have hInt5 : (0 : Int) * 93607760362500000000 ≤ (739141307609256337493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739141307609256337493 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G007082P03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G007082P03AtanMagnitude = N3.frac (739141307609256337493) (93607760362500000000) := rfl
  have hInt8 : (93607760362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (93607760362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (739141307609256337493 : Int) * 93607760362500000000 = (739141307609256337493 : Int) * 93607760362500000000 := rfl
  have hBridge11 : q11EdgeS003G007082P03AtanArgument = q11EdgeS003G007082P03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G007082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS003G007082P03AtanMagnitude = q11EdgeS003G007082P03AtanReduced := by
  have hBridge1 : q11EdgeS003G007082P03AtanMagnitude = N3.frac (739141307609256337493) (93607760362500000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (93607760362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93607760362499999999 rfl
  have hInt5 : (1 : Int) * 93607760362500000000 < (739141307609256337493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645533547246756337492 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (93607760362500000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 93607760362500000000 * (739141307609256337493 : Int) = (93607760362500000000 : Int) * 1 * (739141307609256337493 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G007082P03AtanMagnitude) = N3.frac (93607760362500000000) (739141307609256337493) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G007082P03AtanReduced = N3.frac (93607760362500000000) (739141307609256337493) := rfl
  have hInt14 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (93607760362500000000 : Int) * 739141307609256337493 = (93607760362500000000 : Int) * 739141307609256337493 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G007082P03AtanMagnitude) = q11EdgeS003G007082P03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G007082P03AtanIndex_exact : atIdx q11EdgeS003G007082P03AtanReduced = q11EdgeS003G007082P03AtanIndex := by
  have hBridge1 : q11EdgeS003G007082P03AtanReduced = N3.frac (93607760362500000000) (739141307609256337493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (739141307609256337493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739141307609256337492 rfl
  have hInt12 : (1 : Int) * 739141307609256337493 ≤ (93607760362500000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9720775290743662507 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G007082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (739141307609256337493 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 739141307609256337492 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (93607760362500000000 : Int) * 8 < (3 : Int) * 739141307609256337493 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1468561839927769012478 rfl
  have hBridge25 : q11EdgeS003G007082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G007082P03AtanIndex]
theorem q11EdgeS003G007082P03AtanRatio_exact : (q11EdgeS003G007082P03AtanReduced - (q11EdgeS003G007082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS003G007082P03AtanReduced * ((q11EdgeS003G007082P03AtanIndex : Rat) / 4)) = q11EdgeS003G007082P03AtanRatio := by
  have hBridge1 : q11EdgeS003G007082P03AtanReduced = N3.frac (93607760362500000000) (739141307609256337493) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G007082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G007082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G007082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (2956565230437025349972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((93607760362500000000 : Int) * 4 - (1 : Int) * 739141307609256337493) * (2956565230437025349972 : Int) = (-364710266159256337493 : Int) * 739141307609256337493 * 4 := rfl
  have hBridge16 : (q11EdgeS003G007082P03AtanReduced - ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-364710266159256337493) (2956565230437025349972) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (93607760362500000000 : Int) * (1 : Int) * (739141307609256337493 : Int) = (23401940090625000000 : Int) * 739141307609256337493 * 4 := rfl
  have hBridge22 : (q11EdgeS003G007082P03AtanReduced * ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (23401940090625000000) (739141307609256337493) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 739141307609256337493 + (23401940090625000000 : Int) * 1) * (739141307609256337493 : Int) = (762543247699881337493 : Int) * 1 * 739141307609256337493 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G007082P03AtanReduced * ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (762543247699881337493) (739141307609256337493) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2956565230437025349972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (739141307609256337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (3050172990799525349972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (762543247699881337493 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-364710266159256337493 : Int) * 739141307609256337493 * (3050172990799525349972 : Int) = (-364710266159256337493 : Int) * 2956565230437025349972 * (762543247699881337493 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G007082P03AtanReduced - ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P03AtanReduced * ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-364710266159256337493) (3050172990799525349972) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G007082P03AtanRatio = N3.frac (-364710266159256337493) (3050172990799525349972) := rfl
  have hInt35 : (3050172990799525349972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (3050172990799525349972 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-364710266159256337493 : Int) * 3050172990799525349972 = (-364710266159256337493 : Int) * 3050172990799525349972 := rfl
  have hBridge38 : ((q11EdgeS003G007082P03AtanReduced - ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G007082P03AtanReduced * ((q11EdgeS003G007082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G007082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G007082P03AtanDown_exact : rdn q11EdgeS003G007082P03AtanRatio = q11EdgeS003G007082P03AtanDown := by
  have hBridge1 : q11EdgeS003G007082P03AtanRatio = N3.frac (-364710266159256337493) (3050172990799525349972) := rfl
  have hInt2 : 0 < (3050172990799525349972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-131468995241 : Int) * 3050172990799525349972 ≤ (-364710266159256337493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 267391733955278477684 rfl
  have hInt4 : (-364710266159256337493 : Int) * 1099511627776 < ((-131468995241 : Int)+1) * 3050172990799525349972 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2782781256844246872287 rfl
  have hBridge5 : (rdn q11EdgeS003G007082P03AtanRatio) = N3.frac (-131468995241) 1099511627776 := root129_rdn_cert (-131468995241 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131468995241 : Int) * 1099511627776 = (-131468995241 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G007082P03AtanRatio) = q11EdgeS003G007082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G007082P03AtanUp_exact : rup q11EdgeS003G007082P03AtanRatio = q11EdgeS003G007082P03AtanUp := by
  have hBridge1 : q11EdgeS003G007082P03AtanRatio = N3.frac (-364710266159256337493) (3050172990799525349972) := rfl
  have hInt2 : 0 < (3050172990799525349972 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-131468995240 : Int)-1) * 3050172990799525349972 < (-364710266159256337493 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 267391733955278477683 rfl
  have hInt4 : (-364710266159256337493 : Int) * 1099511627776 ≤ (-131468995240 : Int) * 3050172990799525349972 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2782781256844246872288 rfl
  have hBridge5 : (rup q11EdgeS003G007082P03AtanRatio) = N3.frac (-131468995240) 1099511627776 := root129_rup_cert (-131468995240 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G007082P03AtanUp = N3.frac (-16433624405) (137438953472) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-131468995240 : Int) * 137438953472 = (-16433624405 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G007082P03AtanRatio) = q11EdgeS003G007082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G007082P03AtanH0 : Rat := ((8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS003G007082P03AtanH1 : Rat := ((2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS003G007082P03AtanH2 : Rat := ((1212058369743876441746279078352412364166328070504788515875525835829305501493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G007082P03AtanH3 : Rat := ((143098553025560218844653348088007318097120207540255 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G007082P03AtanH4 : Rat := ((13142627145373818195935207 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G007082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G007082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G007082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G007082P03AtanP1 : Rat := ((17284096709678080648081 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G007082P03AtanP2 : Rat := ((298739999069504653677326591896159948968982561 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G007082P03AtanP3 : Rat := ((5163451034966458259061232347439771319000842566510615331730067115441 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G007082P03AtanP4 : Rat := ((89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G007082P03AtanP5 : Rat := ((1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G007082P03AtanP6 : Rat := ((26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G007082P03AtanH6_exact : hsum (-q11EdgeS003G007082P03AtanDown ^ 2) 6 0 = q11EdgeS003G007082P03AtanH6 := by
  have hBridge1 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge8 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (-17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G007082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G007082P03AtanH5_exact : hsum (-q11EdgeS003G007082P03AtanDown ^ 2) 5 1 = q11EdgeS003G007082P03AtanH5 := by
  have hBridge1 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge8 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (-17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P03AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-17284096709678080648081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH6)) = q11EdgeS003G007082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P03AtanDown ^ 2) 5 0 q11EdgeS003G007082P03AtanH6 q11EdgeS003G007082P03AtanH5 q11EdgeS003G007082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_8a49b2047bf7006b : q11EdgeS003G007082P03AtanH4 = N3.frac (13142627145373818195935207) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanH4_exact : hsum (-q11EdgeS003G007082P03AtanDown ^ 2) 4 2 = q11EdgeS003G007082P03AtanH4 := by
  have hBridge1 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge8 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (-17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P03AtanH4 = N3.frac (13142627145373818195935207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a49b2047bf7006b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P03AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-17284096709678080648081 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-17284096709678080648081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH5) = N3.frac (-17284096709678080648081) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-17284096709678080648081 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13142627145373818195935207 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH5)) = N3.frac (13142627145373818195935207) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13142627145373818195935207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13142627145373818195935207 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH5)) = q11EdgeS003G007082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P03AtanDown ^ 2) 4 1 q11EdgeS003G007082P03AtanH5 q11EdgeS003G007082P03AtanH4 q11EdgeS003G007082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_969b38002ab7a2e9 : q11EdgeS003G007082P03AtanH3 = N3.frac (143098553025560218844653348088007318097120207540255) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanH3_exact : hsum (-q11EdgeS003G007082P03AtanDown ^ 2) 3 3 = q11EdgeS003G007082P03AtanH3 := by
  have hBridge1 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge8 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (-17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P03AtanH3 = N3.frac (143098553025560218844653348088007318097120207540255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_969b38002ab7a2e9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P03AtanH4 = N3.frac (13142627145373818195935207) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_8a49b2047bf7006b
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-17284096709678080648081 : Int) * (13142627145373818195935207 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-227158438599881436787350050129242978402444887767 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH4) = N3.frac (-227158438599881436787350050129242978402444887767) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-227158438599881436787350050129242978402444887767 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143098553025560218844653348088007318097120207540255 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH4)) = N3.frac (143098553025560218844653348088007318097120207540255) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143098553025560218844653348088007318097120207540255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143098553025560218844653348088007318097120207540255 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH4)) = q11EdgeS003G007082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P03AtanDown ^ 2) 3 2 q11EdgeS003G007082P03AtanH4 q11EdgeS003G007082P03AtanH3 q11EdgeS003G007082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_e6dfbd4b0e70dfce : q11EdgeS003G007082P03AtanH2 = N3.frac (1212058369743876441746279078352412364166328070504788515875525835829305501493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanH2_exact : hsum (-q11EdgeS003G007082P03AtanDown ^ 2) 2 4 = q11EdgeS003G007082P03AtanH2 := by
  have hBridge1 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge8 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (-17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P03AtanH2 = N3.frac (1212058369743876441746279078352412364166328070504788515875525835829305501493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6dfbd4b0e70dfce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P03AtanH3 = N3.frac (143098553025560218844653348088007318097120207540255) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_969b38002ab7a2e9
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-17284096709678080648081 : Int) * (143098553025560218844653348088007318097120207540255 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-2473329229508779730989217932486033460423654006003084420549452333296000655 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH3) = N3.frac (-2473329229508779730989217932486033460423654006003084420549452333296000655) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-2473329229508779730989217932486033460423654006003084420549452333296000655 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1212058369743876441746279078352412364166328070504788515875525835829305501493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH3)) = N3.frac (1212058369743876441746279078352412364166328070504788515875525835829305501493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1212058369743876441746279078352412364166328070504788515875525835829305501493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1212058369743876441746279078352412364166328070504788515875525835829305501493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH3)) = q11EdgeS003G007082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P03AtanDown ^ 2) 2 3 q11EdgeS003G007082P03AtanH3 q11EdgeS003G007082P03AtanH2 q11EdgeS003G007082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_24fcd9463cbe4194 : q11EdgeS003G007082P03AtanH1 = N3.frac (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanH1_exact : hsum (-q11EdgeS003G007082P03AtanDown ^ 2) 1 5 = q11EdgeS003G007082P03AtanH1 := by
  have hBridge1 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge8 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (-17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P03AtanH1 = N3.frac (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24fcd9463cbe4194
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P03AtanH2 = N3.frac (1212058369743876441746279078352412364166328070504788515875525835829305501493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6dfbd4b0e70dfce
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17284096709678080648081 : Int) * (1212058369743876441746279078352412364166328070504788515875525835829305501493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-20949334080427913304557420490746988846517635685629796275311119610360496219996550571081512153084933 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH2) = N3.frac (-20949334080427913304557420490746988846517635685629796275311119610360496219996550571081512153084933) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-20949334080427913304557420490746988846517635685629796275311119610360496219996550571081512153084933 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH2)) = N3.frac (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH2)) = q11EdgeS003G007082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P03AtanDown ^ 2) 1 4 q11EdgeS003G007082P03AtanH2 q11EdgeS003G007082P03AtanH1 q11EdgeS003G007082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_40d86a60e0f5ef32 : q11EdgeS003G007082P03AtanH0 = N3.frac (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanH0_exact : hsum (-q11EdgeS003G007082P03AtanDown ^ 2) 0 6 = q11EdgeS003G007082P03AtanH0 := by
  have hBridge1 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge8 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (-17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G007082P03AtanH0 = N3.frac (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40d86a60e0f5ef32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G007082P03AtanH1 = N3.frac (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_24fcd9463cbe4194
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-17284096709678080648081 : Int) * (2446115692408223231861692650135085703519606087636304153013521937424303287056643284705439698258660347 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-42278900190644891160347297938043820093997406602330062518618304952633745124918592794531507580519965480112795518264616344107 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH1) = N3.frac (-42278900190644891160347297938043820093997406602330062518618304952633745124918592794531507580519965480112795518264616344107) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-42278900190644891160347297938043820093997406602330062518618304952633745124918592794531507580519965480112795518264616344107 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH1)) = N3.frac (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G007082P03AtanDown ^ 2)) * q11EdgeS003G007082P03AtanH1)) = q11EdgeS003G007082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G007082P03AtanDown ^ 2) 0 5 q11EdgeS003G007082P03AtanH1 q11EdgeS003G007082P03AtanH0 q11EdgeS003G007082P03AtanH1_exact hBridge33
theorem q11EdgeS003G007082P03AtanP0_exact : (q11EdgeS003G007082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G007082P03AtanP0 := by
  have hBridge1 : q11EdgeS003G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G007082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_e66f86d0680673c1 : q11EdgeS003G007082P03AtanP1 = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanP1_exact : (q11EdgeS003G007082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G007082P03AtanP1 := by
  have hBridge1 : q11EdgeS003G007082P03AtanP1 = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e66f86d0680673c1
  have hBridge2 : q11EdgeS003G007082P03AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge10 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (17284096709678080648081 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03AtanP0 * (q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17284096709678080648081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (17284096709678080648081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P03AtanP0 * (q11EdgeS003G007082P03AtanDown ^ 2)) = q11EdgeS003G007082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03AtanDown ^ 2) 0 q11EdgeS003G007082P03AtanP0 q11EdgeS003G007082P03AtanP1 q11EdgeS003G007082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_71f6dcdf87d50084 : q11EdgeS003G007082P03AtanP2 = N3.frac (298739999069504653677326591896159948968982561) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanP2_exact : (q11EdgeS003G007082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G007082P03AtanP2 := by
  have hBridge1 : q11EdgeS003G007082P03AtanP2 = N3.frac (298739999069504653677326591896159948968982561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71f6dcdf87d50084
  have hBridge2 : q11EdgeS003G007082P03AtanP1 = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_e66f86d0680673c1
  have hBridge3 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge10 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17284096709678080648081 : Int) * (17284096709678080648081 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (298739999069504653677326591896159948968982561 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03AtanP1 * (q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (298739999069504653677326591896159948968982561) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (298739999069504653677326591896159948968982561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (298739999069504653677326591896159948968982561 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P03AtanP1 * (q11EdgeS003G007082P03AtanDown ^ 2)) = q11EdgeS003G007082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03AtanDown ^ 2) 1 q11EdgeS003G007082P03AtanP1 q11EdgeS003G007082P03AtanP2 q11EdgeS003G007082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_172eb5a91a42b793 : q11EdgeS003G007082P03AtanP3 = N3.frac (5163451034966458259061232347439771319000842566510615331730067115441) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanP3_exact : (q11EdgeS003G007082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G007082P03AtanP3 := by
  have hBridge1 : q11EdgeS003G007082P03AtanP3 = N3.frac (5163451034966458259061232347439771319000842566510615331730067115441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_172eb5a91a42b793
  have hBridge2 : q11EdgeS003G007082P03AtanP2 = N3.frac (298739999069504653677326591896159948968982561) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_71f6dcdf87d50084
  have hBridge3 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge10 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (298739999069504653677326591896159948968982561 : Int) * (17284096709678080648081 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (5163451034966458259061232347439771319000842566510615331730067115441 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03AtanP2 * (q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (5163451034966458259061232347439771319000842566510615331730067115441) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (5163451034966458259061232347439771319000842566510615331730067115441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (5163451034966458259061232347439771319000842566510615331730067115441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P03AtanP2 * (q11EdgeS003G007082P03AtanDown ^ 2)) = q11EdgeS003G007082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03AtanDown ^ 2) 2 q11EdgeS003G007082P03AtanP2 q11EdgeS003G007082P03AtanP3 q11EdgeS003G007082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_bc7ef17556137552 : q11EdgeS003G007082P03AtanP4 = N3.frac (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanP4_exact : (q11EdgeS003G007082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G007082P03AtanP4 := by
  have hBridge1 : q11EdgeS003G007082P03AtanP4 = N3.frac (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc7ef17556137552
  have hBridge2 : q11EdgeS003G007082P03AtanP3 = N3.frac (5163451034966458259061232347439771319000842566510615331730067115441) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_172eb5a91a42b793
  have hBridge3 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge10 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (5163451034966458259061232347439771319000842566510615331730067115441 : Int) * (17284096709678080648081 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03AtanP3 * (q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P03AtanP3 * (q11EdgeS003G007082P03AtanDown ^ 2)) = q11EdgeS003G007082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03AtanDown ^ 2) 3 q11EdgeS003G007082P03AtanP3 q11EdgeS003G007082P03AtanP4 q11EdgeS003G007082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6de27e7d590dfba7 : q11EdgeS003G007082P03AtanP5 = N3.frac (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanP5_exact : (q11EdgeS003G007082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G007082P03AtanP5 := by
  have hBridge1 : q11EdgeS003G007082P03AtanP5 = N3.frac (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6de27e7d590dfba7
  have hBridge2 : q11EdgeS003G007082P03AtanP4 = N3.frac (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc7ef17556137552
  have hBridge3 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge10 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (89245587044047641344950681654269571451269533269155767585605165697248529896260859522118721 : Int) * (17284096709678080648081 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03AtanP4 * (q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P03AtanP4 * (q11EdgeS003G007082P03AtanDown ^ 2)) = q11EdgeS003G007082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03AtanDown ^ 2) 4 q11EdgeS003G007082P03AtanP4 q11EdgeS003G007082P03AtanP5 q11EdgeS003G007082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_ac9c55632e823bbc : q11EdgeS003G007082P03AtanP6 = N3.frac (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanP6_exact : (q11EdgeS003G007082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G007082P03AtanP6 := by
  have hBridge1 : q11EdgeS003G007082P03AtanP6 = N3.frac (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac9c55632e823bbc
  have hBridge2 : q11EdgeS003G007082P03AtanP5 = N3.frac (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6de27e7d590dfba7
  have hBridge3 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-131468995241 : Int) * (-131468995241 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (17284096709678080648081 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G007082P03AtanDown ^ 2) = (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanDown) := pow_two q11EdgeS003G007082P03AtanDown
  have hBridge10 : (q11EdgeS003G007082P03AtanDown ^ 2) = N3.frac (17284096709678080648081) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1542529357381312581310671532284490984412837922039736194564086653693399169337622106862344565666781551289902824401 : Int) * (17284096709678080648081 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G007082P03AtanP5 * (q11EdgeS003G007082P03AtanDown ^ 2)) = N3.frac (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G007082P03AtanP5 * (q11EdgeS003G007082P03AtanDown ^ 2)) = q11EdgeS003G007082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G007082P03AtanDown ^ 2) 5 q11EdgeS003G007082P03AtanP5 q11EdgeS003G007082P03AtanP6 q11EdgeS003G007082P03AtanP5_exact hBridge19
def q11EdgeS003G007082P03AtanSeries : QI := ⟨((-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329 : Rat) / (45045 * 2 ^ 520)), ((-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS003G007082P03AtanShifted : QI := ⟨((1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G007082P03AtanPositive : QI := ⟨((21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G007082P03AtanValue : QI := ⟨((794299856311 : Rat) / 549755813888), ((1588599712625 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_2d715d0fa9480430 : q11EdgeS003G007082P03AtanSeries.lo = N3.frac (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a119f250ea0cc83 : q11EdgeS003G007082P03AtanSeries.hi = N3.frac (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanSeries_exact : atser q11EdgeS003G007082P03AtanRatio = q11EdgeS003G007082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G007082P03AtanRatio q11EdgeS003G007082P03AtanDown q11EdgeS003G007082P03AtanUp q11EdgeS003G007082P03AtanH0 q11EdgeS003G007082P03AtanP6 q11EdgeS003G007082P03AtanSeries
    q11EdgeS003G007082P03AtanDown_exact q11EdgeS003G007082P03AtanUp_exact q11EdgeS003G007082P03AtanH0_exact q11EdgeS003G007082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P03AtanDown = N3.frac (-131468995241) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G007082P03AtanUp = N3.frac (-16433624405) (137438953472) := rfl
  have hBridge6 : q11EdgeS003G007082P03AtanH0 = N3.frac (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_40d86a60e0f5ef32
  have hBridge7 : q11EdgeS003G007082P03AtanP6 = N3.frac (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_ac9c55632e823bbc
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-131468995241 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 131468995240 rfl
  have hBridge11 : q11EdgeS003G007082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-131468995241 : Int) * (8905216927380493371997412633052392324458433165550929409439616365460710265163436146597189641535157620445291695367305448203733 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-1170759921845858725719359884119078245807890677744131703672743864427619834623251634844193303326960133136506938199101101716889945775434653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanH0) = N3.frac (-1170759921845858725719359884119078245807890677744131703672743864427619834623251634844193303326960133136506938199101101716889945775434653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G007082P03AtanDown) = N3.frac (131468995241) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-131468995241) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (131468995241 : Int) * (26661226590496188951069161633911937036442887186853261735126431492937191865195990688121377885181944641814183808351240844990342420624481 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (3505124671745166121036748392710628234457201579136711344820664224478272202437355613308909744417347724533794380706428538706480146388040312837094921 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G007082P03AtanDown) * q11EdgeS003G007082P03AtanP6) = N3.frac (3505124671745166121036748392710628234457201579136711344820664224478272202437355613308909744417347724533794380706428538706480146388040312837094921) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (3505124671745166121036748392710628234457201579136711344820664224478272202437355613308909744417347724533794380706428538706480146388040312837094921 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (3505124671745166121036748392710628234457201579136711344820664224478272202437355613308909744417347724533794380706428538706480146388040312837094921 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G007082P03AtanDown) * q11EdgeS003G007082P03AtanP6) / (13 : Rat)) = N3.frac (3505124671745166121036748392710628234457201579136711344820664224478272202437355613308909744417347724533794380706428538706480146388040312837094921) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-1170759921845858725719359884119078245807890677744131703672743864427619834623251634844193303326960133136506938199101101716889945775434653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (3505124671745166121036748392710628234457201579136711344820664224478272202437355613308909744417347724533794380706428538706480146388040312837094921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanH0) - (((-q11EdgeS003G007082P03AtanDown) * q11EdgeS003G007082P03AtanP6) / (13 : Rat))) = N3.frac (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-1170759921845858725719359884119078245807890677744131703672743864427619834623251634844193303326960133136506938199101101716889945775434653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (3505124671745166121036748392710628234457201579136711344820664224478272202437355613308909744417347724533794380706428538706480146388040312837094921 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18399704675150886174805293068454880658138008928542680316837489865924211580599204223386003840938565213959684961435318239839517771541606204509367571275658991818799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanH0) + (((-q11EdgeS003G007082P03AtanDown) * q11EdgeS003G007082P03AtanP6) / (13 : Rat))) = N3.frac (-18399704675150886174805293068454880658138008928542680316837489865924211580599204223386003840938565213959684961435318239839517771541606204509367571275658991818799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-16433624405 : Int) * 1099511627776 - (-131468995241 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G007082P03AtanUp - q11EdgeS003G007082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-18399704675150886174805293068454880658138008928542680316837489865924211580599204223386003840938565213959684961435318239839517771541606204509367571275658991818799 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanH0) + (((-q11EdgeS003G007082P03AtanDown) * q11EdgeS003G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P03AtanUp - q11EdgeS003G007082P03AtanDown)) = N3.frac (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G007082P03AtanSeries.lo = N3.frac (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d715d0fa9480430
  have hBridge53 : q11EdgeS003G007082P03AtanSeries.hi = N3.frac (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a119f250ea0cc83
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanH0) - (((-q11EdgeS003G007082P03AtanDown) * q11EdgeS003G007082P03AtanP6) / (13 : Rat))) = q11EdgeS003G007082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G007082P03AtanDown * q11EdgeS003G007082P03AtanH0) + (((-q11EdgeS003G007082P03AtanDown) * q11EdgeS003G007082P03AtanP6) / (13 : Rat))) + (q11EdgeS003G007082P03AtanUp - q11EdgeS003G007082P03AtanDown)) = q11EdgeS003G007082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_b8e0ccbd6493e40d : q11EdgeS003G007082P03AtanShifted.lo = N3.frac (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f3bb47a1759fff0 : q11EdgeS003G007082P03AtanShifted.hi = N3.frac (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanShifted_exact : atanS q11EdgeS003G007082P03AtanReduced = q11EdgeS003G007082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G007082P03AtanReduced q11EdgeS003G007082P03AtanRatio q11EdgeS003G007082P03AtanIndex q11EdgeS003G007082P03AtanSeries q11EdgeS003G007082P03AtanShifted
    q11EdgeS003G007082P03AtanIndex_exact q11EdgeS003G007082P03AtanRatio_exact q11EdgeS003G007082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G007082P03AtanSeries.lo = N3.frac (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2d715d0fa9480430
  have hBridge9 : q11EdgeS003G007082P03AtanSeries.hi = N3.frac (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a119f250ea0cc83
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18399704675175176688780487069673665324499493582207468723780907275543818783674838649748894715338795958488497181166337434897813321314842111923836690643620059621329 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G007082P03AtanSeries.lo) = N3.frac (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-18399704675010267011356309198392296610921975752300234713501146240433760855352879353410867498580246025547189965594423835727154010213280750444894030464037150840879 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G007082P03AtanSeries.hi) = N3.frac (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G007082P03AtanShifted.lo = N3.frac (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8e0ccbd6493e40d
  have hBridge21 : q11EdgeS003G007082P03AtanShifted.hi = N3.frac (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f3bb47a1759fff0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G007082P03AtanSeries.lo) = q11EdgeS003G007082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G007082P03AtanSeries.hi) = q11EdgeS003G007082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G007082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1e88457010a6f17d : q11EdgeS003G007082P03AtanPositive.lo = N3.frac (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_65ca00b661d8141b : q11EdgeS003G007082P03AtanPositive.hi = N3.frac (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G007082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G007082P03AtanPositive_exact : atanP q11EdgeS003G007082P03AtanMagnitude = q11EdgeS003G007082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G007082P03AtanMagnitude q11EdgeS003G007082P03AtanReduced q11EdgeS003G007082P03AtanShifted q11EdgeS003G007082P03AtanPositive
    q11EdgeS003G007082P03AtanReduced_exact q11EdgeS003G007082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P03AtanMagnitude = N3.frac (739141307609256337493) (93607760362500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93607760362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93607760362499999999 rfl
  have hInt7 : (1 : Int) * 93607760362500000000 < (739141307609256337493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 645533547246756337492 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G007082P03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G007082P03AtanShifted.lo = N3.frac (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b8e0ccbd6493e40d
  have hBridge24 : q11EdgeS003G007082P03AtanShifted.hi = N3.frac (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f3bb47a1759fff0
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1857474868610770104281663987455730210415598671096789903537182887584665382812988811648024260844784344577636614073510189212900326921070333208610479600992972644742788201190348033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P03AtanShifted.hi) = N3.frac (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (1857474868595043091863546208498177107141360318187524827114332970344044472121905580403265653986082891386912440090364587978501330239075836221341572041690628799281191034711878399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P03AtanShifted.lo) = N3.frac (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G007082P03AtanPositive.lo = N3.frac (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e88457010a6f17d
  have hBridge46 : q11EdgeS003G007082P03AtanPositive.hi = N3.frac (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ca00b661d8141b
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G007082P03AtanShifted.hi) = q11EdgeS003G007082P03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G007082P03AtanShifted.lo) = q11EdgeS003G007082P03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G007082P03AtanValue_exact : atanI q11EdgeS003G007082P03AtanArgument = q11EdgeS003G007082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G007082P03AtanArgument q11EdgeS003G007082P03AtanMagnitude q11EdgeS003G007082P03AtanPositive q11EdgeS003G007082P03AtanValue
    q11EdgeS003G007082P03AtanMagnitude_exact q11EdgeS003G007082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P03AtanArgument = N3.frac (739141307609256337493) (93607760362500000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (93607760362500000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 93607760362499999999 rfl
  have hInt7 : (0 : Int) * 93607760362500000000 ≤ (739141307609256337493 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 739141307609256337493 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G007082P03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G007082P03AtanPositive.lo = N3.frac (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e88457010a6f17d
  have hBridge10 : q11EdgeS003G007082P03AtanPositive.hi = N3.frac (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_65ca00b661d8141b
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1588599712622 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14265794735788312138623219977204609108365768115012306767468304743849460607144224696035402723476308936757515994753144032888531611835727632848956063105447952072957197164899991552 rfl
  have hInt13 : (21303898109849726825691304640409668246513834142835136654350599439087951771371712840960581686855103006909040211924342905197328888538661762198493292377621971498742131530955664127 : Int) * 1099511627776 < ((1588599712622 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 479193257479858914851193012155311272794095981388678576759181223739574078760631836436287407405726339128653073899450306972487520275213120159762289420896239927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G007082P03AtanPositive.lo) = N3.frac (1588599712622) 1099511627776 := root129_rdn_cert (1588599712622 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1588599712625 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2067851854211443837458679414983097911407250464881290542759250486777249817276959655027763736470518987646532923623466087842265248690177163781206982304851085213317128443444330495 rfl
  have hInt17 : (21303898109865453838183147359333562205055444560691201332679248676810577608783933502043285467143328742762122836561898682811158730563919230885067295597479019109247320460065854721 : Int) * 1099511627776 ≤ (1588599712625 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 12677136139056727216015733574376822469752613631519694801468235480811784868627896877443926394411516288239636145029128252018753883420763589227511370221493106786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G007082P03AtanPositive.hi) = N3.frac (1588599712625) 1099511627776 := root129_rup_cert (1588599712625 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G007082P03AtanValue.lo = N3.frac (794299856311) (549755813888) := rfl
  have hBridge20 : q11EdgeS003G007082P03AtanValue.hi = N3.frac (1588599712625) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1588599712622 : Int) * 549755813888 = (794299856311 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G007082P03AtanPositive.lo) = q11EdgeS003G007082P03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1588599712625 : Int) * 1099511627776 = (1588599712625 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G007082P03AtanPositive.hi) = q11EdgeS003G007082P03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G007082P03 : EV := ⟨⟨((-474163017469 : Rat) / 1099511627776), ((-237081508731 : Rat) / 549755813888)⟩, ⟨((157114679147 : Rat) / 274877906944), ((1256917433183 : Rat) / 2199023255552)⟩, ⟨((794299856311 : Rat) / 549755813888), ((1588599712625 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS003G007082P03AtU_exact : edge q11EdgeS003G007082P03U q11EdgeS003G007082Y = q11EdgeS003G007082P03 := by
  refine q11Edge082_exact q11EdgeS003G007082P03U q11EdgeS003G007082Y q11EdgeS003G007082P03LogArgument q11EdgeS003G007082P03AtanArgument q11EdgeS003G007082P03LogValue q11EdgeS003G007082P03AtanValue q11EdgeS003G007082P03
    q11EdgeS003G007082P03LogArgument_exact q11EdgeS003G007082P03AtanArgument_exact q11EdgeS003G007082P03LogValue_exact q11EdgeS003G007082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G007082P03U = N3.frac (2217423922827769012479) (1262030543307831511250) := rfl
  have hBridge5 : q11EdgeS003G007082Y = N3.frac (224658624870000000) (1009624434646265209) := rfl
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
  have hInt17 : 0 < (1262030543307831511250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1262030543307831511249 rfl
  have hInt18 : (0 : Int) * 1262030543307831511250 ≤ (2217423922827769012479 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2217423922827769012479 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G007082P03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1009624434646265209 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1009624434646265208 rfl
  have hInt22 : (0 : Int) * 1009624434646265209 ≤ (224658624870000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 224658624870000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G007082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G007082P03LogValue.lo = N3.frac (157114679147) (137438953472) := rfl
  have hBridge25 : q11EdgeS003G007082P03LogValue.hi = N3.frac (1256917433183) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (157114679147 : Int) * (274877906944 : Int) = (157114679147 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.lo) = N3.frac (157114679147) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1256917433183 : Int) * (2199023255552 : Int) = (1256917433183 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.hi) = N3.frac (1256917433183) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G007082P03AtanValue.lo = N3.frac (794299856311) (549755813888) := rfl
  have hBridge37 : q11EdgeS003G007082P03AtanValue.hi = N3.frac (1588599712625) (1099511627776) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((157114679147 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-117763227797 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.lo) - (1 : Rat)) = N3.frac (-117763227797) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (346904314243855872095808389120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (2217423922827769012479 : Int) * (-117763227797 : Int) * (346904314243855872095808389120000 : Int) = (-261130998546483910613862212678763 : Int) * 1262030543307831511250 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.lo) - (1 : Rat))) = N3.frac (-261130998546483910613862212678763) (346904314243855872095808389120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (224658624870000000 : Int) * (794299856311 : Int) * (4336303928048198401197604864 : Int) = (1394111823853655086363828125 : Int) * 1009624434646265209 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.lo) = N3.frac (1394111823853655086363828125) (4336303928048198401197604864) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (346904314243855872095808389120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (4336303928048198401197604864 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (346904314243855872095808389120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-261130998546483910613862212678763 : Int) * 4336303928048198401197604864 + (1394111823853655086363828125 : Int) * 346904314243855872095808389120000) * (346904314243855872095808389120000 : Int) = (-149602052638191503704755962678763 : Int) * 346904314243855872095808389120000 * 4336303928048198401197604864 := rfl
  have hBridge57 : ((q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.lo)) = N3.frac (-149602052638191503704755962678763) (346904314243855872095808389120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1256917433183 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-942105822369 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.hi) - (1 : Rat)) = N3.frac (-942105822369) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1262030543307831511250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2775234513950846976766467112960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (2217423922827769012479 : Int) * (-942105822369 : Int) * (2775234513950846976766467112960000 : Int) = (-2089047988356349317451103318342751 : Int) * 1262030543307831511250 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.hi) - (1 : Rat))) = N3.frac (-2089047988356349317451103318342751) (2775234513950846976766467112960000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1009624434646265209 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (224658624870000000 : Int) * (1588599712625 : Int) * (8672607856096396802395209728 : Int) = (2788223647712575609248046875 : Int) * 1009624434646265209 * 1099511627776 := rfl
  have hBridge72 : (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.hi) = N3.frac (2788223647712575609248046875) (8672607856096396802395209728) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2775234513950846976766467112960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (8672607856096396802395209728 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2775234513950846976766467112960000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2089047988356349317451103318342751 : Int) * 8672607856096396802395209728 + (2788223647712575609248046875 : Int) * 2775234513950846976766467112960000) * (2775234513950846976766467112960000 : Int) = (-1196816421088325122491728318342751 : Int) * 2775234513950846976766467112960000 * 8672607856096396802395209728 := rfl
  have hBridge77 : ((q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.hi)) = N3.frac (-1196816421088325122491728318342751) (2775234513950846976766467112960000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (346904314243855872095808389120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-474163017469 : Int) * 346904314243855872095808389120000 ≤ (-149602052638191503704755962678763 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 32121983253659814214698021158912 rfl
  have hInt80 : (-149602052638191503704755962678763 : Int) * 1099511627776 < ((-474163017469 : Int)+1) * 346904314243855872095808389120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 314782330990196057881110367961087 rfl
  have hBridge81 : (rdn ((q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.lo))) = N3.frac (-474163017469) 1099511627776 := root129_rdn_cert (-474163017469 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2775234513950846976766467112960000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-474163017462 : Int)-1) * 2775234513950846976766467112960000 < (-1196816421088325122491728318342751 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2524763267764308558674402920628223 rfl
  have hInt84 : (-1196816421088325122491728318342751 : Int) * 1099511627776 ≤ (-474163017462 : Int) * 2775234513950846976766467112960000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 250471246186538418092064192331776 rfl
  have hBridge85 : (rup ((q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.hi))) = N3.frac (-474163017462) 1099511627776 := root129_rup_cert (-474163017462 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G007082P03.g.lo = N3.frac (-474163017469) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-474163017469 : Int) * 1099511627776 = (-474163017469 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.lo))) = q11EdgeS003G007082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G007082P03.g.hi = N3.frac (-237081508731) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-474163017462 : Int) * 549755813888 = (-237081508731 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G007082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS003G007082Y * q11EdgeS003G007082P03AtanValue.hi))) = q11EdgeS003G007082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G007082P03.l.lo = N3.frac (157114679147) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (157114679147 : Int) * 274877906944 = (157114679147 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.lo) = q11EdgeS003G007082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G007082P03.l.hi = N3.frac (1256917433183) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1256917433183 : Int) * 2199023255552 = (1256917433183 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G007082P03LogValue.hi) = q11EdgeS003G007082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G007082P03.a.lo = N3.frac (794299856311) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (794299856311 : Int) * 549755813888 = (794299856311 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS003G007082P03AtanValue.lo = q11EdgeS003G007082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G007082P03.a.hi = N3.frac (1588599712625) (1099511627776) := rfl
  have hInt112 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (1588599712625 : Int) * 1099511627776 = (1588599712625 : Int) * 1099511627776 := rfl
  have hBridge115 : q11EdgeS003G007082P03AtanValue.hi = q11EdgeS003G007082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G007082P03_exact : edge (q11EdgeS003G007082X - pinnedEdge 3) q11EdgeS003G007082Y = q11EdgeS003G007082P03 := by
  rw [q11EdgeS003G007082P03U_exact]
  exact q11EdgeS003G007082P03AtU_exact

end Li2Lean.P0.Q11Data
end
