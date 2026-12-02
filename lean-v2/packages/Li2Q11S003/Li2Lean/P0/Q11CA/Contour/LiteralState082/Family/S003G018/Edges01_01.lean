/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S003G018.Coordinates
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
def q11EdgeS003G018082P01U : Rat := ((5055922057217180750863 : Rat) / 2542989228451674122500)
def q11EdgeS003G018082P01LogArgument : Rat := ((26125947380963769810840919448927416475244769 : Rat) / 6466794216021240840371714372936145006250000)
def q11EdgeS003G018082P01AtanArgument : Rat := ((5055922057217180750863 : Rat) / 750732663675000000000)
theorem q11EdgeS003G018082P01U_exact : q11EdgeS003G018082X - pinnedEdge 1 = q11EdgeS003G018082P01U := by
  have hBridge1 : q11EdgeS003G018082X = N3.frac (12019086035773117093601) (5085978456903348245000) := rfl
  have hBridge2 : pinnedEdge 1 = N3.frac (12) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (5085978456903348245000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((12019086035773117093601 : Int) * 32 - (12 : Int) * 5085978456903348245000) * (2542989228451674122500 : Int) = (5055922057217180750863 : Int) * 5085978456903348245000 * 32 := rfl
  have hBridge7 : (q11EdgeS003G018082X - pinnedEdge 1) = N3.frac (5055922057217180750863) (2542989228451674122500) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS003G018082P01U = N3.frac (5055922057217180750863) (2542989228451674122500) := rfl
  have hInt9 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (5055922057217180750863 : Int) * 2542989228451674122500 = (5055922057217180750863 : Int) * 2542989228451674122500 := rfl
  have hBridge12 : (q11EdgeS003G018082X - pinnedEdge 1) = q11EdgeS003G018082P01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS003G018082P01LogArgument_exact : q11EdgeS003G018082P01U ^ 2 + q11EdgeS003G018082Y ^ 2 = q11EdgeS003G018082P01LogArgument := by
  have hBridge1 : q11EdgeS003G018082P01U = N3.frac (5055922057217180750863) (2542989228451674122500) := rfl
  have hInt2 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (5055922057217180750863 : Int) * (5055922057217180750863 : Int) * (6466794216021240840371714372936145006250000 : Int) = (25562347848655209146335294448927416475244769 : Int) * 2542989228451674122500 * 2542989228451674122500 := rfl
  have hBridge6 : (q11EdgeS003G018082P01U * q11EdgeS003G018082P01U) = N3.frac (25562347848655209146335294448927416475244769) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01U ^ 2) = (q11EdgeS003G018082P01U * q11EdgeS003G018082P01U) := pow_two q11EdgeS003G018082P01U
  have hBridge8 : (q11EdgeS003G018082P01U ^ 2) = N3.frac (25562347848655209146335294448927416475244769) (6466794216021240840371714372936145006250000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt10 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (300293065470000000 : Int) * (300293065470000000 : Int) * (1034687074563398534459474299669783201 : Int) = (90175925169369706320900000000000000 : Int) * 1017195691380669649 * 1017195691380669649 := rfl
  have hBridge14 : (q11EdgeS003G018082Y * q11EdgeS003G018082Y) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS003G018082Y ^ 2) = (q11EdgeS003G018082Y * q11EdgeS003G018082Y) := pow_two q11EdgeS003G018082Y
  have hBridge16 : (q11EdgeS003G018082Y ^ 2) = N3.frac (90175925169369706320900000000000000) (1034687074563398534459474299669783201) := hBridge15.trans hBridge14
  have hInt17 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1034687074563398534459474299669783201 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((25562347848655209146335294448927416475244769 : Int) * 1034687074563398534459474299669783201 + (90175925169369706320900000000000000 : Int) * 6466794216021240840371714372936145006250000) * (6466794216021240840371714372936145006250000 : Int) = (26125947380963769810840919448927416475244769 : Int) * 6466794216021240840371714372936145006250000 * 1034687074563398534459474299669783201 := rfl
  have hBridge21 : ((q11EdgeS003G018082P01U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = N3.frac (26125947380963769810840919448927416475244769) (6466794216021240840371714372936145006250000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS003G018082P01LogArgument = N3.frac (26125947380963769810840919448927416475244769) (6466794216021240840371714372936145006250000) := rfl
  have hInt23 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (26125947380963769810840919448927416475244769 : Int) * 6466794216021240840371714372936145006250000 = (26125947380963769810840919448927416475244769 : Int) * 6466794216021240840371714372936145006250000 := rfl
  have hBridge26 : ((q11EdgeS003G018082P01U ^ 2) + (q11EdgeS003G018082Y ^ 2)) = q11EdgeS003G018082P01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS003G018082P01AtanArgument_exact : q11EdgeS003G018082P01U / q11EdgeS003G018082Y = q11EdgeS003G018082P01AtanArgument := by
  have hBridge1 : q11EdgeS003G018082P01U = N3.frac (5055922057217180750863) (2542989228451674122500) := rfl
  have hBridge2 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
  have hInt3 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (300293065470000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (5055922057217180750863 : Int) * 1017195691380669649 * (750732663675000000000 : Int) = (5055922057217180750863 : Int) * 2542989228451674122500 * (300293065470000000 : Int) := rfl
  have hBridge8 : (q11EdgeS003G018082P01U / q11EdgeS003G018082Y) = N3.frac (5055922057217180750863) (750732663675000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS003G018082P01AtanArgument = N3.frac (5055922057217180750863) (750732663675000000000) := rfl
  have hInt10 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (5055922057217180750863 : Int) * 750732663675000000000 = (5055922057217180750863 : Int) * 750732663675000000000 := rfl
  have hBridge13 : (q11EdgeS003G018082P01U / q11EdgeS003G018082Y) = q11EdgeS003G018082P01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS003G018082P01LogK : Int := 2
def q11EdgeS003G018082P01LogDown : Rat := ((1110510941451 : Rat) / 1099511627776)
def q11EdgeS003G018082P01LogUp : Rat := ((277627735363 : Rat) / 274877906944)
def q11EdgeS003G018082P01LogY : Rat := ((10999313675 : Rat) / 2210022569227)
theorem q11EdgeS003G018082P01LogK_exact : logRed q11EdgeS003G018082P01LogArgument = q11EdgeS003G018082P01LogK := by
  have hBridge1 : q11EdgeS003G018082P01LogArgument = N3.frac (26125947380963769810840919448927416475244769) (6466794216021240840371714372936145006250000) := rfl
  have hInt2 : (6466794216021240840371714372936145006250000 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-3072538195034012240308899466200344036290671 : Int) * 26125947380963769810840919448927416475244769 + (12413101225733566152797139470043014983858969 : Int) * 6466794216021240840371714372936145006250000 = 1 := rfl
  have hBridge4 : q11EdgeS003G018082P01LogArgument.num = (26125947380963769810840919448927416475244769 : Int) ∧ q11EdgeS003G018082P01LogArgument.den = (6466794216021240840371714372936145006250000 : Nat) := N3.canonical hInt2 (-3072538195034012240308899466200344036290671) (12413101225733566152797139470043014983858969) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 144 ≤ 26125947380963769810840919448927416475244769 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (26125947380963769810840919448927416475244769 : Nat) < 2 ^ (144 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 26125947380963769810840919448927416475244769 = 144 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 142 ≤ 6466794216021240840371714372936145006250000 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (6466794216021240840371714372936145006250000 : Nat) < 2 ^ (142 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 6466794216021240840371714372936145006250000 = 142 := N3.log2 hInt8 hInt9
  have hBridge11 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt12 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt13 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge14 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (2 : Int) = (4 : Rat) := hBridge14
  have hBridge16 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge15.trans hBridge11
  have hInt17 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (26125947380963769810840919448927416475244769 : Int) * 1 * (25867176864084963361486857491744580025000000 : Int) = (26125947380963769810840919448927416475244769 : Int) * 6466794216021240840371714372936145006250000 * (4 : Int) := rfl
  have hBridge22 : (q11EdgeS003G018082P01LogArgument / pow2z (2 : Int)) = N3.frac (26125947380963769810840919448927416475244769) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (26125947380963769810840919448927416475244769 : Int) * 3 ≤ (4 : Int) * 25867176864084963361486857491744580025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 25090865313448544013424671620196070674265693 rfl
  have hBridge42 : (q11EdgeS003G018082P01LogArgument / pow2z (2 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (25867176864084963361486857491744580025000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 25867176864084963361486857491744580024999999 rfl
  have hInt45 : (2 : Int) * 25867176864084963361486857491744580025000000 ≤ (26125947380963769810840919448927416475244769 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 26643488414721382709549043363293089375734307 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS003G018082P01LogArgument / pow2z (2 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (144 : Int) - 142 = 2 := rfl
  have he : (Nat.log2 q11EdgeS003G018082P01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS003G018082P01LogArgument.den : Int) = 2 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 26125947380963769810840919448927416475244769 : Int) - (Nat.log2 6466794216021240840371714372936145006250000 : Int)) = 2
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS003G018082P01LogArgument (2) he hBridge42 hBridge46
theorem q11EdgeS003G018082P01LogDown_exact : rdn (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK) = q11EdgeS003G018082P01LogDown := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogArgument = N3.frac (26125947380963769810840919448927416475244769) (6466794216021240840371714372936145006250000) := rfl
  have hInt10 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26125947380963769810840919448927416475244769 : Int) * 1 * (25867176864084963361486857491744580025000000 : Int) = (26125947380963769810840919448927416475244769 : Int) * 6466794216021240840371714372936145006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK) = N3.frac (26125947380963769810840919448927416475244769) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25867176864084963361486857491744580025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1110510941451 : Int) * 25867176864084963361486857491744580025000000 ≤ (26125947380963769810840919448927416475244769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 19080008181455206357934561981297254944103744 rfl
  have hInt18 : (26125947380963769810840919448927416475244769 : Int) * 1099511627776 < ((1110510941451 : Int)+1) * 25867176864084963361486857491744580025000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6787168682629757003552295510447325080896255 rfl
  have hBridge19 : (rdn (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK)) = N3.frac (1110510941451) 1099511627776 := root129_rdn_cert (1110510941451 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P01LogDown = N3.frac (1110510941451) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1110510941451 : Int) * 1099511627776 = (1110510941451 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK)) = q11EdgeS003G018082P01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P01LogUp_exact : rup (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK) = q11EdgeS003G018082P01LogUp := by
  have hBridge1 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt2 : 0 ≤ (2 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hInt3 : ((2 : Int) ^ 2) = 4 := rfl
  have hBridge4 : pow2z (2 : Int) = (4 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (2 : Int) = (4 : Rat) := hBridge4
  have hBridge6 : pow2z (2 : Int) = N3.frac (4) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS003G018082P01LogK = pow2z (2 : Int) := by simp only [q11EdgeS003G018082P01LogK]
  have hBridge8 : pow2z q11EdgeS003G018082P01LogK = N3.frac (4) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogArgument = N3.frac (26125947380963769810840919448927416475244769) (6466794216021240840371714372936145006250000) := rfl
  have hInt10 : (6466794216021240840371714372936145006250000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (25867176864084963361486857491744580025000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26125947380963769810840919448927416475244769 : Int) * 1 * (25867176864084963361486857491744580025000000 : Int) = (26125947380963769810840919448927416475244769 : Int) * 6466794216021240840371714372936145006250000 * (4 : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK) = N3.frac (26125947380963769810840919448927416475244769) (25867176864084963361486857491744580025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (25867176864084963361486857491744580025000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1110510941452 : Int)-1) * 25867176864084963361486857491744580025000000 < (26125947380963769810840919448927416475244769 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 19080008181455206357934561981297254944103743 rfl
  have hInt18 : (26125947380963769810840919448927416475244769 : Int) * 1099511627776 ≤ (1110510941452 : Int) * 25867176864084963361486857491744580025000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 6787168682629757003552295510447325080896256 rfl
  have hBridge19 : (rup (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK)) = N3.frac (1110510941452) 1099511627776 := root129_rup_cert (1110510941452 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS003G018082P01LogUp = N3.frac (277627735363) (274877906944) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1110510941452 : Int) * 274877906944 = (277627735363 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS003G018082P01LogArgument / pow2z q11EdgeS003G018082P01LogK)) = q11EdgeS003G018082P01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS003G018082P01LogY_exact : logCoordinate q11EdgeS003G018082P01LogDown = q11EdgeS003G018082P01LogY := by
  have hBridge1 : q11EdgeS003G018082P01LogDown = N3.frac (1110510941451) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1110510941451 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (10999313675 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS003G018082P01LogDown - (1 : Rat)) = N3.frac (10999313675) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1110510941451 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2210022569227 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS003G018082P01LogDown + (1 : Rat)) = N3.frac (2210022569227) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (10999313675 : Int) * 1099511627776 * (2210022569227 : Int) = (10999313675 : Int) * 1099511627776 * (2210022569227 : Int) := rfl
  have hBridge19 : ((q11EdgeS003G018082P01LogDown - (1 : Rat)) / (q11EdgeS003G018082P01LogDown + (1 : Rat))) = N3.frac (10999313675) (2210022569227) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS003G018082P01LogDown = ((q11EdgeS003G018082P01LogDown - (1 : Rat)) / (q11EdgeS003G018082P01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS003G018082P01LogDown = N3.frac (10999313675) (2210022569227) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt23 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (10999313675 : Int) * 2210022569227 = (10999313675 : Int) * 2210022569227 := rfl
  have hBridge26 : logCoordinate q11EdgeS003G018082P01LogDown = q11EdgeS003G018082P01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS003G018082P01LogH0 : Rat := ((275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876 : Rat) / 275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251)
def q11EdgeS003G018082P01LogH1 : Rat := ((18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273 : Rat) / 56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819)
def q11EdgeS003G018082P01LogH2 : Rat := ((11535146954892414285328346218570361415890847974589693758671463344785142335136 : Rat) / 57674714296711252720708013902292249449680612265910293666237191851010942410055)
def q11EdgeS003G018082P01LogH3 : Rat := ((2361730820203943153006863024182883630597872152045759 : Rat) / 16531797232097149278183785147471918188354298363067813)
def q11EdgeS003G018082P01LogH4 : Rat := ((53727286185531699459203444 : Rat) / 483535775892778290730375371)
def q11EdgeS003G018082P01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P01LogP1 : Rat := ((120984901321042005625 : Rat) / 4884199756492710007377529)
def q11EdgeS003G018082P01LogP2 : Rat := ((14637346347662271637832105625722531640625 : Rat) / 23855407261323447731866933834735812681607934145841)
def q11EdgeS003G018082P01LogP3 : Rat := ((1770897903473834544019489370502756361109190350783771728515625 : Rat) / 116514574336790409536783866469277271615516388415980391244923619901032206889)
def q11EdgeS003G018082P01LogP4 : Rat := ((214251908101422043086925560282252515170489261540951114816581134002954254150390625 : Rat) / 569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281)
def q11EdgeS003G018082P01LogP5 : Rat := ((25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625 : Rat) / 2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649)
def q11EdgeS003G018082P01LogP6 : Rat := ((3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625 : Rat) / 13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321)
theorem q11EdgeS003G018082P01LogH6_exact : hsum (q11EdgeS003G018082P01LogY ^ 2) 6 0 = q11EdgeS003G018082P01LogH6 := by
  have hBridge1 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt2 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge6 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge8 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS003G018082P01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS003G018082P01LogH5_exact : hsum (q11EdgeS003G018082P01LogY ^ 2) 5 1 = q11EdgeS003G018082P01LogH5 := by
  have hBridge1 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt2 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge6 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge8 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P01LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120984901321042005625 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4884199756492710007377529 * 1 := rfl
  have hBridge23 : ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH6)) = q11EdgeS003G018082P01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 5 0 q11EdgeS003G018082P01LogH6 q11EdgeS003G018082P01LogH5 q11EdgeS003G018082P01LogH6_exact hBridge32
theorem q11EdgeS003G018082P01LogH4_exact : hsum (q11EdgeS003G018082P01LogY ^ 2) 4 2 = q11EdgeS003G018082P01LogH4 := by
  have hBridge1 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt2 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge6 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge8 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogH4 = N3.frac (53727286185531699459203444) (483535775892778290730375371) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P01LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (53726197321419810081152819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120984901321042005625 : Int) * (1 : Int) * (53726197321419810081152819 : Int) = (120984901321042005625 : Int) * 4884199756492710007377529 * 11 := rfl
  have hBridge23 : ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH5) = N3.frac (120984901321042005625) (53726197321419810081152819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (53726197321419810081152819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (483535775892778290730375371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 53726197321419810081152819 + (120984901321042005625 : Int) * 9) * (483535775892778290730375371 : Int) = (53727286185531699459203444 : Int) * 9 * 53726197321419810081152819 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH5)) = N3.frac (53727286185531699459203444) (483535775892778290730375371) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (483535775892778290730375371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (483535775892778290730375371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (53727286185531699459203444 : Int) * 483535775892778290730375371 = (53727286185531699459203444 : Int) * 483535775892778290730375371 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH5)) = q11EdgeS003G018082P01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 4 1 q11EdgeS003G018082P01LogH5 q11EdgeS003G018082P01LogH4 q11EdgeS003G018082P01LogH5_exact hBridge32
theorem q11EdgeS003G018082P01LogH3_exact : hsum (q11EdgeS003G018082P01LogY ^ 2) 3 3 = q11EdgeS003G018082P01LogH3 := by
  have hBridge1 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt2 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge6 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge8 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogH3 = N3.frac (2361730820203943153006863024182883630597872152045759) (16531797232097149278183785147471918188354298363067813) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P01LogH4 = N3.frac (53727286185531699459203444) (483535775892778290730375371) := rfl
  have hInt19 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (483535775892778290730375371 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (2361685318871021325454826449638845455479185480438259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120984901321042005625 : Int) * (53727286185531699459203444 : Int) * (2361685318871021325454826449638845455479185480438259 : Int) = (6500190417403936005224934862596445526667372500 : Int) * 4884199756492710007377529 * 483535775892778290730375371 := rfl
  have hBridge23 : ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH4) = N3.frac (6500190417403936005224934862596445526667372500) (2361685318871021325454826449638845455479185480438259) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2361685318871021325454826449638845455479185480438259 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (16531797232097149278183785147471918188354298363067813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 2361685318871021325454826449638845455479185480438259 + (6500190417403936005224934862596445526667372500 : Int) * 7) * (16531797232097149278183785147471918188354298363067813 : Int) = (2361730820203943153006863024182883630597872152045759 : Int) * 7 * 2361685318871021325454826449638845455479185480438259 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH4)) = N3.frac (2361730820203943153006863024182883630597872152045759) (16531797232097149278183785147471918188354298363067813) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (16531797232097149278183785147471918188354298363067813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (16531797232097149278183785147471918188354298363067813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (2361730820203943153006863024182883630597872152045759 : Int) * 16531797232097149278183785147471918188354298363067813 = (2361730820203943153006863024182883630597872152045759 : Int) * 16531797232097149278183785147471918188354298363067813 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH4)) = q11EdgeS003G018082P01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 3 2 q11EdgeS003G018082P01LogH4 q11EdgeS003G018082P01LogH3 q11EdgeS003G018082P01LogH4_exact hBridge32
theorem q11EdgeS003G018082P01LogH2_exact : hsum (q11EdgeS003G018082P01LogY ^ 2) 2 4 = q11EdgeS003G018082P01LogH2 := by
  have hBridge1 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt2 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge6 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge8 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogH2 = N3.frac (11535146954892414285328346218570361415890847974589693758671463344785142335136) (57674714296711252720708013902292249449680612265910293666237191851010942410055) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P01LogH3 = N3.frac (2361730820203943153006863024182883630597872152045759) (16531797232097149278183785147471918188354298363067813) := rfl
  have hInt19 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (16531797232097149278183785147471918188354298363067813 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11534942859342250544141602780458449889936122453182058733247438370202188482011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120984901321042005625 : Int) * (2361730820203943153006863024182883630597872152045759 : Int) * (11534942859342250544141602780458449889936122453182058733247438370202188482011 : Int) = (40819110032748237348687622382305190945104281527005084804994916590770625 : Int) * 4884199756492710007377529 * 16531797232097149278183785147471918188354298363067813 := rfl
  have hBridge23 : ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH3) = N3.frac (40819110032748237348687622382305190945104281527005084804994916590770625) (11534942859342250544141602780458449889936122453182058733247438370202188482011) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11534942859342250544141602780458449889936122453182058733247438370202188482011 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (57674714296711252720708013902292249449680612265910293666237191851010942410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 11534942859342250544141602780458449889936122453182058733247438370202188482011 + (40819110032748237348687622382305190945104281527005084804994916590770625 : Int) * 5) * (57674714296711252720708013902292249449680612265910293666237191851010942410055 : Int) = (11535146954892414285328346218570361415890847974589693758671463344785142335136 : Int) * 5 * 11534942859342250544141602780458449889936122453182058733247438370202188482011 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH3)) = N3.frac (11535146954892414285328346218570361415890847974589693758671463344785142335136) (57674714296711252720708013902292249449680612265910293666237191851010942410055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57674714296711252720708013902292249449680612265910293666237191851010942410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (57674714296711252720708013902292249449680612265910293666237191851010942410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11535146954892414285328346218570361415890847974589693758671463344785142335136 : Int) * 57674714296711252720708013902292249449680612265910293666237191851010942410055 = (11535146954892414285328346218570361415890847974589693758671463344785142335136 : Int) * 57674714296711252720708013902292249449680612265910293666237191851010942410055 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH3)) = q11EdgeS003G018082P01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 2 3 q11EdgeS003G018082P01LogH3 q11EdgeS003G018082P01LogH2 q11EdgeS003G018082P01LogH3_exact hBridge32
theorem q11EdgeS003G018082P01LogH1_exact : hsum (q11EdgeS003G018082P01LogY ^ 2) 1 5 = q11EdgeS003G018082P01LogH1 := by
  have hBridge1 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt2 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge6 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge8 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogH1 = N3.frac (18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273) (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P01LogH2 = N3.frac (11535146954892414285328346218570361415890847974589693758671463344785142335136) (57674714296711252720708013902292249449680612265910293666237191851010942410055) := rfl
  have hInt19 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (57674714296711252720708013902292249449680612265910293666237191851010942410055 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120984901321042005625 : Int) * (11535146954892414285328346218570361415890847974589693758671463344785142335136 : Int) * (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) = (279115723212275384307841561601534563821997503630099438971485841006478127870166152301831469428000 : Int) * 4884199756492710007377529 * 57674714296711252720708013902292249449680612265910293666237191851010942410055 := rfl
  have hBridge23 : ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH2) = N3.frac (279115723212275384307841561601534563821997503630099438971485841006478127870166152301831469428000) (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 + (279115723212275384307841561601534563821997503630099438971485841006478127870166152301831469428000 : Int) * 3) * (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) = (18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273 : Int) * 3 * 56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH2)) = N3.frac (18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273) (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273 : Int) * 56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 = (18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273 : Int) * 56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH2)) = q11EdgeS003G018082P01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 1 4 q11EdgeS003G018082P01LogH2 q11EdgeS003G018082P01LogH1 q11EdgeS003G018082P01LogH2_exact hBridge32
theorem q11EdgeS003G018082P01LogH0_exact : hsum (q11EdgeS003G018082P01LogY ^ 2) 0 6 = q11EdgeS003G018082P01LogH0 := by
  have hBridge1 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt2 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge6 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge8 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS003G018082P01LogH0 = N3.frac (275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876) (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS003G018082P01LogH1 = N3.frac (18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273) (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819) := rfl
  have hInt19 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (120984901321042005625 : Int) * (18779934150642127011888700926064423514961946532837365746259868579083237344168769375541308897970138273 : Int) * (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) = (2272088480031104548190359642071249363159260483245417454368164141434339191921562930981537197243196908557207655522493785625 : Int) * 4884199756492710007377529 * 56338965104756744209513179253508465941194373606001206940462691279726692598122697628167021199502130819 := rfl
  have hBridge23 : ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH1) = N3.frac (2272088480031104548190359642071249363159260483245417454368164141434339191921562930981537197243196908557207655522493785625) (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 + (2272088480031104548190359642071249363159260483245417454368164141434339191921562930981537197243196908557207655522493785625 : Int) * 1) * (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) = (275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876 : Int) * 1 * 275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH1)) = N3.frac (275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876) (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876 : Int) * 275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 = (275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876 : Int) * 275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS003G018082P01LogY ^ 2) * q11EdgeS003G018082P01LogH1)) = q11EdgeS003G018082P01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 0 5 q11EdgeS003G018082P01LogH1 q11EdgeS003G018082P01LogH0 q11EdgeS003G018082P01LogH1_exact hBridge32
theorem q11EdgeS003G018082P01LogP0_exact : (q11EdgeS003G018082P01LogY ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P01LogP0 := by
  have hBridge1 : q11EdgeS003G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS003G018082P01LogP1_exact : (q11EdgeS003G018082P01LogY ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P01LogP1 := by
  have hBridge1 : q11EdgeS003G018082P01LogP1 = N3.frac (120984901321042005625) (4884199756492710007377529) := rfl
  have hBridge2 : q11EdgeS003G018082P01LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt4 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge8 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge10 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (120984901321042005625 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 1 * 4884199756492710007377529 := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogP0 * (q11EdgeS003G018082P01LogY ^ 2)) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (120984901321042005625 : Int) * 4884199756492710007377529 = (120984901321042005625 : Int) * 4884199756492710007377529 := rfl
  have hBridge19 : (q11EdgeS003G018082P01LogP0 * (q11EdgeS003G018082P01LogY ^ 2)) = q11EdgeS003G018082P01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 0 q11EdgeS003G018082P01LogP0 q11EdgeS003G018082P01LogP1 q11EdgeS003G018082P01LogP0_exact hBridge19
theorem q11EdgeS003G018082P01LogP2_exact : (q11EdgeS003G018082P01LogY ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P01LogP2 := by
  have hBridge1 : q11EdgeS003G018082P01LogP2 = N3.frac (14637346347662271637832105625722531640625) (23855407261323447731866933834735812681607934145841) := rfl
  have hBridge2 : q11EdgeS003G018082P01LogP1 = N3.frac (120984901321042005625) (4884199756492710007377529) := rfl
  have hBridge3 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt4 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge8 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge10 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge9.trans hBridge8
  have hInt11 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (23855407261323447731866933834735812681607934145841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (120984901321042005625 : Int) * (120984901321042005625 : Int) * (23855407261323447731866933834735812681607934145841 : Int) = (14637346347662271637832105625722531640625 : Int) * 4884199756492710007377529 * 4884199756492710007377529 := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogP1 * (q11EdgeS003G018082P01LogY ^ 2)) = N3.frac (14637346347662271637832105625722531640625) (23855407261323447731866933834735812681607934145841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (23855407261323447731866933834735812681607934145841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (23855407261323447731866933834735812681607934145841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14637346347662271637832105625722531640625 : Int) * 23855407261323447731866933834735812681607934145841 = (14637346347662271637832105625722531640625 : Int) * 23855407261323447731866933834735812681607934145841 := rfl
  have hBridge19 : (q11EdgeS003G018082P01LogP1 * (q11EdgeS003G018082P01LogY ^ 2)) = q11EdgeS003G018082P01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 1 q11EdgeS003G018082P01LogP1 q11EdgeS003G018082P01LogP2 q11EdgeS003G018082P01LogP1_exact hBridge19
theorem q11EdgeS003G018082P01LogP3_exact : (q11EdgeS003G018082P01LogY ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P01LogP3 := by
  have hBridge1 : q11EdgeS003G018082P01LogP3 = N3.frac (1770897903473834544019489370502756361109190350783771728515625) (116514574336790409536783866469277271615516388415980391244923619901032206889) := rfl
  have hBridge2 : q11EdgeS003G018082P01LogP2 = N3.frac (14637346347662271637832105625722531640625) (23855407261323447731866933834735812681607934145841) := rfl
  have hBridge3 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt4 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge8 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge10 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge9.trans hBridge8
  have hInt11 : (23855407261323447731866933834735812681607934145841 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (116514574336790409536783866469277271615516388415980391244923619901032206889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (14637346347662271637832105625722531640625 : Int) * (120984901321042005625 : Int) * (116514574336790409536783866469277271615516388415980391244923619901032206889 : Int) = (1770897903473834544019489370502756361109190350783771728515625 : Int) * 23855407261323447731866933834735812681607934145841 * 4884199756492710007377529 := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogP2 * (q11EdgeS003G018082P01LogY ^ 2)) = N3.frac (1770897903473834544019489370502756361109190350783771728515625) (116514574336790409536783866469277271615516388415980391244923619901032206889) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (116514574336790409536783866469277271615516388415980391244923619901032206889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (116514574336790409536783866469277271615516388415980391244923619901032206889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1770897903473834544019489370502756361109190350783771728515625 : Int) * 116514574336790409536783866469277271615516388415980391244923619901032206889 = (1770897903473834544019489370502756361109190350783771728515625 : Int) * 116514574336790409536783866469277271615516388415980391244923619901032206889 := rfl
  have hBridge19 : (q11EdgeS003G018082P01LogP2 * (q11EdgeS003G018082P01LogY ^ 2)) = q11EdgeS003G018082P01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 2 q11EdgeS003G018082P01LogP2 q11EdgeS003G018082P01LogP3 q11EdgeS003G018082P01LogP2_exact hBridge19
theorem q11EdgeS003G018082P01LogP4_exact : (q11EdgeS003G018082P01LogY ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P01LogP4 := by
  have hBridge1 : q11EdgeS003G018082P01LogP4 = N3.frac (214251908101422043086925560282252515170489261540951114816581134002954254150390625) (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281) := rfl
  have hBridge2 : q11EdgeS003G018082P01LogP3 = N3.frac (1770897903473834544019489370502756361109190350783771728515625) (116514574336790409536783866469277271615516388415980391244923619901032206889) := rfl
  have hBridge3 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt4 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge8 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge10 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge9.trans hBridge8
  have hInt11 : (116514574336790409536783866469277271615516388415980391244923619901032206889 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1770897903473834544019489370502756361109190350783771728515625 : Int) * (120984901321042005625 : Int) * (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 : Int) = (214251908101422043086925560282252515170489261540951114816581134002954254150390625 : Int) * 116514574336790409536783866469277271615516388415980391244923619901032206889 * 4884199756492710007377529 := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogP3 * (q11EdgeS003G018082P01LogY ^ 2)) = N3.frac (214251908101422043086925560282252515170489261540951114816581134002954254150390625) (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (214251908101422043086925560282252515170489261540951114816581134002954254150390625 : Int) * 569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 = (214251908101422043086925560282252515170489261540951114816581134002954254150390625 : Int) * 569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 := rfl
  have hBridge19 : (q11EdgeS003G018082P01LogP3 * (q11EdgeS003G018082P01LogY ^ 2)) = q11EdgeS003G018082P01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 3 q11EdgeS003G018082P01LogP3 q11EdgeS003G018082P01LogP4 q11EdgeS003G018082P01LogP3_exact hBridge19
theorem q11EdgeS003G018082P01LogP5_exact : (q11EdgeS003G018082P01LogY ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P01LogP5 := by
  have hBridge1 : q11EdgeS003G018082P01LogP5 = N3.frac (25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625) (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649) := rfl
  have hBridge2 : q11EdgeS003G018082P01LogP4 = N3.frac (214251908101422043086925560282252515170489261540951114816581134002954254150390625) (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281) := rfl
  have hBridge3 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt4 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge8 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge10 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge9.trans hBridge8
  have hInt11 : (569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (214251908101422043086925560282252515170489261540951114816581134002954254150390625 : Int) * (120984901321042005625 : Int) * (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 : Int) = (25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625 : Int) * 569080455603603476863769487409176423648428016222234413540027184643703965637603006345121426257597281 * 4884199756492710007377529 := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogP4 * (q11EdgeS003G018082P01LogY ^ 2)) = N3.frac (25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625) (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625 : Int) * 2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 = (25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625 : Int) * 2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 := rfl
  have hBridge19 : (q11EdgeS003G018082P01LogP4 * (q11EdgeS003G018082P01LogY ^ 2)) = q11EdgeS003G018082P01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 4 q11EdgeS003G018082P01LogP4 q11EdgeS003G018082P01LogP5 q11EdgeS003G018082P01LogP4_exact hBridge19
theorem q11EdgeS003G018082P01LogP6_exact : (q11EdgeS003G018082P01LogY ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P01LogP6 := by
  have hBridge1 : q11EdgeS003G018082P01LogP6 = N3.frac (3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625) (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321) := rfl
  have hBridge2 : q11EdgeS003G018082P01LogP5 = N3.frac (25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625) (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649) := rfl
  have hBridge3 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hInt4 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge8 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge10 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge9.trans hBridge8
  have hInt11 : (2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (25921245959495506127953141932329600692993829992129689409555825626610015411759167304520511627197265625 : Int) * (120984901321042005625 : Int) * (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 : Int) = (3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625 : Int) * 2779502622683880569897633609278489579749268504988352263842424483457457480738755584422292573080453080736161523058295410898649 * 4884199756492710007377529 := rfl
  have hBridge15 : (q11EdgeS003G018082P01LogP5 * (q11EdgeS003G018082P01LogY ^ 2)) = N3.frac (3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625) (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625 : Int) * 13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 = (3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625 : Int) * 13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 := rfl
  have hBridge19 : (q11EdgeS003G018082P01LogP5 * (q11EdgeS003G018082P01LogY ^ 2)) = q11EdgeS003G018082P01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01LogY ^ 2) 5 q11EdgeS003G018082P01LogP5 q11EdgeS003G018082P01LogP6 q11EdgeS003G018082P01LogP5_exact hBridge19
def q11EdgeS003G018082P01LogPositive : QI := ⟨((1535191429875 : Rat) / 1099511627776), ((1535191429877 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P01LogPositive_exact : logPos q11EdgeS003G018082P01LogArgument q11EdgeS003G018082P01LogK = q11EdgeS003G018082P01LogPositive := by
  refine q11LogPos082_exact q11EdgeS003G018082P01LogArgument q11EdgeS003G018082P01LogK q11EdgeS003G018082P01LogDown q11EdgeS003G018082P01LogUp q11EdgeS003G018082P01LogY q11EdgeS003G018082P01LogH0 q11EdgeS003G018082P01LogP6 q11EdgeS003G018082P01LogPositive
    q11EdgeS003G018082P01LogDown_exact q11EdgeS003G018082P01LogUp_exact q11EdgeS003G018082P01LogY_exact q11EdgeS003G018082P01LogH0_exact q11EdgeS003G018082P01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P01LogDown = N3.frac (1110510941451) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P01LogUp = N3.frac (277627735363) (274877906944) := rfl
  have hBridge6 : q11EdgeS003G018082P01LogY = N3.frac (10999313675) (2210022569227) := rfl
  have hBridge7 : q11EdgeS003G018082P01LogH0 = N3.frac (275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876) (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251) := rfl
  have hBridge8 : q11EdgeS003G018082P01LogP6 = N3.frac (3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625) (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1110510941451 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1110510941450 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS003G018082P01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt14 : 0 < (2210022569227 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2210022569226 rfl
  have hInt15 : (0 : Int) * 2210022569227 ≤ (10999313675 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10999313675 rfl
  have hBridge16 : (0 : Rat) ≤ q11EdgeS003G018082P01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (10999313675 : Int) * (275173031734184207524413917678212539644540741254330119537854392026429724932328724420737946272162098189788547990426768172751876 : Int) * (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 : Int) = (3026714490945021318792323901078287436868676614373389936797106494375119434874651788116329346022807838435633921269494920248604472068704300 : Int) * 2210022569227 * 275170759645704176419865727318570468395177581993846874120400023862288290593136802857806964734964854992879990782771245678966251 := rfl
  have hBridge21 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0) = N3.frac (3026714490945021318792323901078287436868676614373389936797106494375119434874651788116329346022807838435633921269494920248604472068704300) (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2 : Int) * (3026714490945021318792323901078287436868676614373389936797106494375119434874651788116329346022807838435633921269494920248604472068704300 : Int) * (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 : Int) = (6053428981890042637584647802156574873737353228746779873594212988750238869749303576232658692045615676871267842538989840497208944137408600 : Int) * 1 * 608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 := rfl
  have hBridge26 : ((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) = N3.frac (6053428981890042637584647802156574873737353228746779873594212988750238869749303576232658692045615676871267842538989840497208944137408600) (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (30002484124509430644440844731102656563814700137504455368684998400614533221641079453812343529607704437533549719677988111684247819206320810596092320525862932887867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (10999313675 : Int) * (3136079384528022609970669009814400001186772950242770318799453470560799979769808809683174232609000270857870578765869140625 : Int) * (30002484124509430644440844731102656563814700137504455368684998400614533221641079453812343529607704437533549719677988111684247819206320810596092320525862932887867 : Int) = (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875 : Int) * 2210022569227 * 13575646032883458302355599019436047934043843357907582945792069452807354319762066657531203880817979626970890153093090899983526903480260433261699058321 := rfl
  have hBridge31 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) = N3.frac (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875) (30002484124509430644440844731102656563814700137504455368684998400614533221641079453812343529607704437533549719677988111684247819206320810596092320525862932887867) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2210022569227 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (10999313675 : Int) * (10999313675 : Int) * (4884199756492710007377529 : Int) = (120984901321042005625 : Int) * 2210022569227 * 2210022569227 := rfl
  have hBridge36 : (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) = N3.frac (120984901321042005625) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS003G018082P01LogY ^ 2) = (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogY) := pow_two q11EdgeS003G018082P01LogY
  have hBridge38 : (q11EdgeS003G018082P01LogY ^ 2) = N3.frac (120984901321042005625) (4884199756492710007377529) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((1 : Int) * 4884199756492710007377529 - (120984901321042005625 : Int) * 1) * (4884199756492710007377529 : Int) = (4884078771591388965371904 : Int) * 1 * 4884199756492710007377529 := rfl
  have hBridge43 : ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2)) = N3.frac (4884078771591388965371904) (4884199756492710007377529) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (30002484124509430644440844731102656563814700137504455368684998400614533221641079453812343529607704437533549719677988111684247819206320810596092320525862932887867 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (4884199756492710007377529 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (30001740942870234860126117826913293301590343133402495905959255019763610153030264118414278572596353848232155533803210067202212278054122072222494417798314948820992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (4884078771591388965371904 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875 : Int) * 4884199756492710007377529 * (30001740942870234860126117826913293301590343133402495905959255019763610153030264118414278572596353848232155533803210067202212278054122072222494417798314948820992 : Int) = (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875 : Int) * 30002484124509430644440844731102656563814700137504455368684998400614533221641079453812343529607704437533549719677988111684247819206320810596092320525862932887867 * (4884078771591388965371904 : Int) := rfl
  have hBridge49 : ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))) = N3.frac (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875) (30001740942870234860126117826913293301590343133402495905959255019763610153030264118414278572596353848232155533803210067202212278054122072222494417798314948820992) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (30001740942870234860126117826913293301590343133402495905959255019763610153030264118414278572596353848232155533803210067202212278054122072222494417798314948820992 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (2 : Int) * (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875 : Int) * (15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 : Int) = (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875 : Int) * 1 * 30001740942870234860126117826913293301590343133402495905959255019763610153030264118414278572596353848232155533803210067202212278054122072222494417798314948820992 := rfl
  have hBridge54 : ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2)))) = N3.frac (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875) (15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge60 : (q11EdgeS003G018082P01LogK : Rat) = (2 : Rat) := by simp only [q11EdgeS003G018082P01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS003G018082P01LogK : Rat) = N3.frac (2) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : (0 : Int) * 1 ≤ (2 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2 rfl
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS003G018082P01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt67 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : ((277627735363 : Int) * 1099511627776 - (1110510941451 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := rfl
  have hBridge70 : (q11EdgeS003G018082P01LogUp - q11EdgeS003G018082P01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1110510941451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1110510941451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1 : Int) * 1099511627776 * (1110510941451 : Int) = (1 : Int) * 1099511627776 * (1110510941451 : Int) := rfl
  have hBridge76 : ((q11EdgeS003G018082P01LogUp - q11EdgeS003G018082P01LogDown) / q11EdgeS003G018082P01LogDown) = N3.frac (1) (1110510941451) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt78 : (15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : ((6053428981890042637584647802156574873737353228746779873594212988750238869749303576232658692045615676871267842538989840497208944137408600 : Int) * 15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 - (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875 : Int) * 608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977) * (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) = (4927570664297538634177379258420445001547185265850906214854832464635711357362286908924701668462050253053763890004517045127444758698522933785358475112106636615525 : Int) * 608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 * 15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 := rfl
  have hBridge81 : (((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) = N3.frac (4927570664297538634177379258420445001547185265850906214854832464635711357362286908924701668462050253053763890004517045127444758698522933785358475112106636615525) (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (2 : Int) * (693147180559945309417 : Int) * (500000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge86 : ((q11EdgeS003G018082P01LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : ((4927570664297538634177379258420445001547185265850906214854832464635711357362286908924701668462050253053763890004517045127444758698522933785358475112106636615525 : Int) * 500000000000000000000 + (693147180559945309417 : Int) * 495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368) * (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 : Int) = (329581785915770544821710629983091591320088276682788712062409957519409951477769587219247546260696448637487130362349885399952303965589500746718785179651026654808138829328750227881 : Int) * 495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 * 500000000000000000000 := rfl
  have hBridge91 : ((((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) + ((q11EdgeS003G018082P01LogK : Rat) * L2.lo)) = N3.frac (329581785915770544821710629983091591320088276682788712062409957519409951477769587219247546260696448637487130362349885399952303965589500746718785179651026654808138829328750227881) (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : ((6053428981890042637584647802156574873737353228746779873594212988750238869749303576232658692045615676871267842538989840497208944137408600 : Int) * 15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 + (34494720860124662514559570988550239144973687940725398137454938141265617136421781392483610754143807607325679838399589061737060546875 : Int) * 608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977) * (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) = (4927570664297538634177379260697096578315412991811837900099148248203974761450163185996727585785580984057601461908435354900936060782017803119731353186752632709275 : Int) * 608133589208344436225035725370950108071559163294954922048789316469126475612002172784899144158381613950914136021820187222448216068444157977 * 15000870471435117430063058913456646650795171566701247952979627509881805076515132059207139286298176924116077766901605033601106139027061036111247208899157474410496 := rfl
  have hBridge96 : (((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) = N3.frac (4927570664297538634177379260697096578315412991811837900099148248203974761450163185996727585785580984057601461908435354900936060782017803119731353186752632709275) (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (1110510941451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : ((4927570664297538634177379260697096578315412991811837900099148248203974761450163185996727585785580984057601461908435354900936060782017803119731353186752632709275 : Int) * 1110510941451 + (1 : Int) * 495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368) * (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) = (4927570664743305269227864659547671279012990494978133321382297900170913117610861623362707902319696494127982428514408443074642854853571879291252949963451942822043 : Int) * 495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 * 1110510941451 := rfl
  have hBridge101 : ((((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) + ((q11EdgeS003G018082P01LogUp - q11EdgeS003G018082P01LogDown) / q11EdgeS003G018082P01LogDown)) = N3.frac (4927570664743305269227864659547671279012990494978133321382297900170913117610861623362707902319696494127982428514408443074642854853571879291252949963451942822043) (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (2 : Int) * (693147180559945309418 : Int) * (250000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge106 : ((q11EdgeS003G018082P01LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (250000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : ((4927570664743305269227864659547671279012990494978133321382297900170913117610861623362707902319696494127982428514408443074642854853571879291252949963451942822043 : Int) * 250000000000000000000 + (346573590279972654709 : Int) * 495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368) * (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 : Int) = (329581785915983102917661969157477589105584972734107531959813649173108626693083131554655854942617284588806772301229647608384911248595479749539547565985985367667225970264335437399 : Int) * 495028725557358875192080944144069339476240661701141182448327707826099567524999357953835596447839838495830566307752966108836502587893014191671157893672196655546368 * 250000000000000000000 := rfl
  have hBridge111 : (((((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) + ((q11EdgeS003G018082P01LogUp - q11EdgeS003G018082P01LogDown) / q11EdgeS003G018082P01LogDown)) + ((q11EdgeS003G018082P01LogK : Rat) * L2.hi)) = N3.frac (329581785915983102917661969157477589105584972734107531959813649173108626693083131554655854942617284588806772301229647608384911248595479749539547565985985367667225970264335437399) (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt113 : (1535191429875 : Int) * 236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 ≤ (329581785915770544821710629983091591320088276682788712062409957519409951477769587219247546260696448637487130362349885399952303965589500746718785179651026654808138829328750227881 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 211277022442409753021334029164545227257509882135427198216366755340658042967178570026389919865190953958265761758710274629030697869572981434299617376441709208245212493169249222656 rfl
  have hInt114 : (329581785915770544821710629983091591320088276682788712062409957519409951477769587219247546260696448637487130362349885399952303965589500746718785179651026654808138829328750227881 : Int) * 1099511627776 < ((1535191429875 : Int)+1) * 236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 24771068281275928890173073870460980912542008095295792987097613396610198688647692425657235728604745397732547523474786877639539951954983249076293331829411175754787506830750777343 rfl
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) + ((q11EdgeS003G018082P01LogK : Rat) * L2.lo))) = N3.frac (1535191429875) 1099511627776 := root129_rdn_cert (1535191429875 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt117 : ((1535191429877 : Int)-1) * 236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 < (329581785915983102917661969157477589105584972734107531959813649173108626693083131554655854942617284588806772301229647608384911248595479749539547565985985367667225970264335437399 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 208939029795148202026051276602942579142925288842414533362718063607532215756085900028194123477516258101431500214069840456017135779978763719388339817619274067760429773455437594623 rfl
  have hInt118 : (329581785915983102917661969157477589105584972734107531959813649173108626693083131554655854942617284588806772301229647608384911248595479749539547565985985367667225970264335437399 : Int) * 1099511627776 ≤ (1535191429877 : Int) * 236048090723685681911507103035006208170051890230722991203464368737268241655826262452047155593795699355998309282185061506670237821527964683375910708271120384000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 27109060928537479885455826432063629027126601388308457840746305129736025899740362423853032116279441254566809068115221050653102041549200963987570890651846316239570226544562405376 rfl
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) + ((q11EdgeS003G018082P01LogUp - q11EdgeS003G018082P01LogDown) / q11EdgeS003G018082P01LogDown)) + ((q11EdgeS003G018082P01LogK : Rat) * L2.hi))) = N3.frac (1535191429877) 1099511627776 := root129_rup_cert (1535191429877 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS003G018082P01LogPositive.lo = N3.frac (1535191429875) (1099511627776) := rfl
  have hBridge121 : q11EdgeS003G018082P01LogPositive.hi = N3.frac (1535191429877) (1099511627776) := rfl
  have hInt122 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (1535191429875 : Int) * 1099511627776 = (1535191429875 : Int) * 1099511627776 := rfl
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) - ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) + ((q11EdgeS003G018082P01LogK : Rat) * L2.lo))) = q11EdgeS003G018082P01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (1535191429877 : Int) * 1099511627776 = (1535191429877 : Int) * 1099511627776 := rfl
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogH0)) + ((2 : Rat) * ((q11EdgeS003G018082P01LogY * q11EdgeS003G018082P01LogP6) / ((1 : Rat) - (q11EdgeS003G018082P01LogY ^ 2))))) + ((q11EdgeS003G018082P01LogUp - q11EdgeS003G018082P01LogDown) / q11EdgeS003G018082P01LogDown)) + ((q11EdgeS003G018082P01LogK : Rat) * L2.hi))) = q11EdgeS003G018082P01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS003G018082P01LogValue : QI := ⟨((1535191429875 : Rat) / 1099511627776), ((1535191429877 : Rat) / 1099511627776)⟩
theorem q11EdgeS003G018082P01LogValue_exact : logI q11EdgeS003G018082P01LogArgument = q11EdgeS003G018082P01LogValue := by
  refine q11LogI082_exact q11EdgeS003G018082P01LogArgument q11EdgeS003G018082P01LogK q11EdgeS003G018082P01LogPositive q11EdgeS003G018082P01LogValue q11EdgeS003G018082P01LogK_exact q11EdgeS003G018082P01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P01LogArgument = N3.frac (26125947380963769810840919448927416475244769) (6466794216021240840371714372936145006250000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (6466794216021240840371714372936145006250000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 6466794216021240840371714372936145006249999 rfl
  have hInt7 : (0 : Int) * 6466794216021240840371714372936145006250000 < (26125947380963769810840919448927416475244769 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 26125947380963769810840919448927416475244768 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS003G018082P01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P01LogPositive.lo = N3.frac (1535191429875) (1099511627776) := rfl
  have hBridge10 : q11EdgeS003G018082P01LogPositive.hi = N3.frac (1535191429877) (1099511627776) := rfl
  have hBridge11 : q11EdgeS003G018082P01LogValue.lo = N3.frac (1535191429875) (1099511627776) := rfl
  have hBridge12 : q11EdgeS003G018082P01LogValue.hi = N3.frac (1535191429877) (1099511627776) := rfl
  have hInt13 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1535191429875 : Int) * 1099511627776 = (1535191429875 : Int) * 1099511627776 := rfl
  have hBridge16 : q11EdgeS003G018082P01LogPositive.lo = q11EdgeS003G018082P01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1535191429877 : Int) * 1099511627776 = (1535191429877 : Int) * 1099511627776 := rfl
  have hBridge20 : q11EdgeS003G018082P01LogPositive.hi = q11EdgeS003G018082P01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS003G018082P01AtanMagnitude : Rat := ((5055922057217180750863 : Rat) / 750732663675000000000)
def q11EdgeS003G018082P01AtanReduced : Rat := ((750732663675000000000 : Rat) / 5055922057217180750863)
def q11EdgeS003G018082P01AtanRatio : Rat := ((-2052991402517180750863 : Rat) / 20974420892543723003452)
def q11EdgeS003G018082P01AtanDown : Rat := ((-107620988935 : Rat) / 1099511627776)
def q11EdgeS003G018082P01AtanUp : Rat := ((-53810494467 : Rat) / 549755813888)
def q11EdgeS003G018082P01AtanIndex : Nat := 1
theorem q11EdgeS003G018082P01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS003G018082P01AtanArgument = q11EdgeS003G018082P01AtanMagnitude := by
  have hBridge1 : q11EdgeS003G018082P01AtanArgument = N3.frac (5055922057217180750863) (750732663675000000000) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt5 : (0 : Int) * 750732663675000000000 ≤ (5055922057217180750863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5055922057217180750863 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS003G018082P01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS003G018082P01AtanMagnitude = N3.frac (5055922057217180750863) (750732663675000000000) := rfl
  have hInt8 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5055922057217180750863 : Int) * 750732663675000000000 = (5055922057217180750863 : Int) * 750732663675000000000 := rfl
  have hBridge11 : q11EdgeS003G018082P01AtanArgument = q11EdgeS003G018082P01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS003G018082P01AtanReduced_exact : q11AtanPArg082 q11EdgeS003G018082P01AtanMagnitude = q11EdgeS003G018082P01AtanReduced := by
  have hBridge1 : q11EdgeS003G018082P01AtanMagnitude = N3.frac (5055922057217180750863) (750732663675000000000) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt5 : (1 : Int) * 750732663675000000000 < (5055922057217180750863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4305189393542180750862 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS003G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (750732663675000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 750732663675000000000 * (5055922057217180750863 : Int) = (750732663675000000000 : Int) * 1 * (5055922057217180750863 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS003G018082P01AtanMagnitude) = N3.frac (750732663675000000000) (5055922057217180750863) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS003G018082P01AtanReduced = N3.frac (750732663675000000000) (5055922057217180750863) := rfl
  have hInt14 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (750732663675000000000 : Int) * 5055922057217180750863 = (750732663675000000000 : Int) * 5055922057217180750863 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS003G018082P01AtanMagnitude) = q11EdgeS003G018082P01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS003G018082P01AtanIndex_exact : atIdx q11EdgeS003G018082P01AtanReduced = q11EdgeS003G018082P01AtanIndex := by
  have hBridge1 : q11EdgeS003G018082P01AtanReduced = N3.frac (750732663675000000000) (5055922057217180750863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt11 : 0 < (5055922057217180750863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5055922057217180750862 rfl
  have hInt12 : (1 : Int) * 5055922057217180750863 ≤ (750732663675000000000 : Int) * 8 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 949939252182819249137 rfl
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS003G018082P01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := rfl
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (5055922057217180750863 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5055922057217180750862 rfl
  have hInt23 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt24 : (750732663675000000000 : Int) * 8 < (3 : Int) * 5055922057217180750863 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9161904862251542252588 rfl
  have hBridge25 : q11EdgeS003G018082P01AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS003G018082P01AtanIndex]
theorem q11EdgeS003G018082P01AtanRatio_exact : (q11EdgeS003G018082P01AtanReduced - (q11EdgeS003G018082P01AtanIndex : Rat) / 4) / (1 + q11EdgeS003G018082P01AtanReduced * ((q11EdgeS003G018082P01AtanIndex : Rat) / 4)) = q11EdgeS003G018082P01AtanRatio := by
  have hBridge1 : q11EdgeS003G018082P01AtanReduced = N3.frac (750732663675000000000) (5055922057217180750863) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS003G018082P01AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS003G018082P01AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS003G018082P01AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (20223688228868723003452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((750732663675000000000 : Int) * 4 - (1 : Int) * 5055922057217180750863) * (20223688228868723003452 : Int) = (-2052991402517180750863 : Int) * 5055922057217180750863 * 4 := rfl
  have hBridge16 : (q11EdgeS003G018082P01AtanReduced - ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-2052991402517180750863) (20223688228868723003452) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (750732663675000000000 : Int) * (1 : Int) * (5055922057217180750863 : Int) = (187683165918750000000 : Int) * 5055922057217180750863 * 4 := rfl
  have hBridge22 : (q11EdgeS003G018082P01AtanReduced * ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat))) = N3.frac (187683165918750000000) (5055922057217180750863) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 5055922057217180750863 + (187683165918750000000 : Int) * 1) * (5055922057217180750863 : Int) = (5243605223135930750863 : Int) * 1 * 5055922057217180750863 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS003G018082P01AtanReduced * ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (5243605223135930750863) (5055922057217180750863) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (20223688228868723003452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (5055922057217180750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (20974420892543723003452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (5243605223135930750863 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (-2052991402517180750863 : Int) * 5055922057217180750863 * (20974420892543723003452 : Int) = (-2052991402517180750863 : Int) * 20223688228868723003452 * (5243605223135930750863 : Int) := rfl
  have hBridge33 : ((q11EdgeS003G018082P01AtanReduced - ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P01AtanReduced * ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-2052991402517180750863) (20974420892543723003452) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS003G018082P01AtanRatio = N3.frac (-2052991402517180750863) (20974420892543723003452) := rfl
  have hInt35 : (20974420892543723003452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (20974420892543723003452 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (-2052991402517180750863 : Int) * 20974420892543723003452 = (-2052991402517180750863 : Int) * 20974420892543723003452 := rfl
  have hBridge38 : ((q11EdgeS003G018082P01AtanReduced - ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS003G018082P01AtanReduced * ((q11EdgeS003G018082P01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS003G018082P01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS003G018082P01AtanDown_exact : rdn q11EdgeS003G018082P01AtanRatio = q11EdgeS003G018082P01AtanDown := by
  have hBridge1 : q11EdgeS003G018082P01AtanRatio = N3.frac (-2052991402517180750863) (20974420892543723003452) := rfl
  have hInt2 : 0 < (20974420892543723003452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (-107620988935 : Int) * 20974420892543723003452 ≤ (-2052991402517180750863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2682206170421612032932 rfl
  have hInt4 : (-2052991402517180750863 : Int) * 1099511627776 < ((-107620988935 : Int)+1) * 20974420892543723003452 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 18292214722122110970519 rfl
  have hBridge5 : (rdn q11EdgeS003G018082P01AtanRatio) = N3.frac (-107620988935) 1099511627776 := root129_rdn_cert (-107620988935 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107620988935 : Int) * 1099511627776 = (-107620988935 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS003G018082P01AtanRatio) = q11EdgeS003G018082P01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS003G018082P01AtanUp_exact : rup q11EdgeS003G018082P01AtanRatio = q11EdgeS003G018082P01AtanUp := by
  have hBridge1 : q11EdgeS003G018082P01AtanRatio = N3.frac (-2052991402517180750863) (20974420892543723003452) := rfl
  have hInt2 : 0 < (20974420892543723003452 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((-107620988934 : Int)-1) * 20974420892543723003452 < (-2052991402517180750863 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2682206170421612032931 rfl
  have hInt4 : (-2052991402517180750863 : Int) * 1099511627776 ≤ (-107620988934 : Int) * 20974420892543723003452 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 18292214722122110970520 rfl
  have hBridge5 : (rup q11EdgeS003G018082P01AtanRatio) = N3.frac (-107620988934) 1099511627776 := root129_rup_cert (-107620988934 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS003G018082P01AtanUp = N3.frac (-53810494467) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (-107620988934 : Int) * 549755813888 = (-53810494467 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS003G018082P01AtanRatio) = q11EdgeS003G018082P01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS003G018082P01AtanH0 : Rat := ((1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593 : Rat) / (693 * 2 ^ 400))
def q11EdgeS003G018082P01AtanH1 : Rat := ((490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471 : Rat) / (693 * 2 ^ 320))
def q11EdgeS003G018082P01AtanH2 : Rat := ((1216107843357218705715044388413156830387310648881101909943423239747967775893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS003G018082P01AtanH3 : Rat := ((143618950711775116930617078236516522245964098776799 : Rat) / (693 * 2 ^ 160))
def q11EdgeS003G018082P01AtanH4 : Rat := ((13193943520426794389859911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS003G018082P01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS003G018082P01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS003G018082P01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS003G018082P01AtanP1 : Rat := ((11582277259347392434225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS003G018082P01AtanP2 : Rat := ((134149146512395744062866423081906770951350625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS003G018082P01AtanP3 : Rat := ((1553752609011382786623869365082770745693392458988236087670225140625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS003G018082P01AtanP4 : Rat := ((17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS003G018082P01AtanP5 : Rat := ((208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS003G018082P01AtanP6 : Rat := ((2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS003G018082P01AtanH6_exact : hsum (-q11EdgeS003G018082P01AtanDown ^ 2) 6 0 = q11EdgeS003G018082P01AtanH6 := by
  have hBridge1 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge8 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (-11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS003G018082P01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS003G018082P01AtanH5_exact : hsum (-q11EdgeS003G018082P01AtanDown ^ 2) 5 1 = q11EdgeS003G018082P01AtanH5 := by
  have hBridge1 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge8 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (-11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P01AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-11582277259347392434225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH6)) = q11EdgeS003G018082P01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P01AtanDown ^ 2) 5 0 q11EdgeS003G018082P01AtanH6 q11EdgeS003G018082P01AtanH5 q11EdgeS003G018082P01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_ecec9d43115681dd : q11EdgeS003G018082P01AtanH4 = N3.frac (13193943520426794389859911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanH4_exact : hsum (-q11EdgeS003G018082P01AtanDown ^ 2) 4 2 = q11EdgeS003G018082P01AtanH4 := by
  have hBridge1 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge8 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (-11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P01AtanH4 = N3.frac (13193943520426794389859911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecec9d43115681dd
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P01AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-11582277259347392434225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-11582277259347392434225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH5) = N3.frac (-11582277259347392434225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-11582277259347392434225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13193943520426794389859911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH5)) = N3.frac (13193943520426794389859911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13193943520426794389859911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13193943520426794389859911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH5)) = q11EdgeS003G018082P01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P01AtanDown ^ 2) 4 1 q11EdgeS003G018082P01AtanH5 q11EdgeS003G018082P01AtanH4 q11EdgeS003G018082P01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_2de5a80745212f98 : q11EdgeS003G018082P01AtanH3 = N3.frac (143618950711775116930617078236516522245964098776799) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanH3_exact : hsum (-q11EdgeS003G018082P01AtanDown ^ 2) 3 3 = q11EdgeS003G018082P01AtanH3 := by
  have hBridge1 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge8 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (-11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P01AtanH3 = N3.frac (143618950711775116930617078236516522245964098776799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2de5a80745212f98
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P01AtanH4 = N3.frac (13193943520426794389859911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_ecec9d43115681dd
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-11582277259347392434225 : Int) * (13193943520426794389859911 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-152815911997753138792531457485070957139031853975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH4) = N3.frac (-152815911997753138792531457485070957139031853975) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-152815911997753138792531457485070957139031853975 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143618950711775116930617078236516522245964098776799 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH4)) = N3.frac (143618950711775116930617078236516522245964098776799) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143618950711775116930617078236516522245964098776799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143618950711775116930617078236516522245964098776799 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH4)) = q11EdgeS003G018082P01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P01AtanDown ^ 2) 3 2 q11EdgeS003G018082P01AtanH4 q11EdgeS003G018082P01AtanH3 q11EdgeS003G018082P01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_52b8d419564d3a24 : q11EdgeS003G018082P01AtanH2 = N3.frac (1216107843357218705715044388413156830387310648881101909943423239747967775893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanH2_exact : hsum (-q11EdgeS003G018082P01AtanDown ^ 2) 2 4 = q11EdgeS003G018082P01AtanH2 := by
  have hBridge1 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge8 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (-11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P01AtanH2 = N3.frac (1216107843357218705715044388413156830387310648881101909943423239747967775893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52b8d419564d3a24
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P01AtanH3 = N3.frac (143618950711775116930617078236516522245964098776799) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_2de5a80745212f98
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11582277259347392434225 : Int) * (143618950711775116930617078236516522245964098776799 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1663434506840326937236155920337140216227138330740405606969971549563545775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH3) = N3.frac (-1663434506840326937236155920337140216227138330740405606969971549563545775) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1663434506840326937236155920337140216227138330740405606969971549563545775 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1216107843357218705715044388413156830387310648881101909943423239747967775893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH3)) = N3.frac (1216107843357218705715044388413156830387310648881101909943423239747967775893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1216107843357218705715044388413156830387310648881101909943423239747967775893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1216107843357218705715044388413156830387310648881101909943423239747967775893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH3)) = q11EdgeS003G018082P01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P01AtanDown ^ 2) 2 3 q11EdgeS003G018082P01AtanH3 q11EdgeS003G018082P01AtanH2 q11EdgeS003G018082P01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1f23032d8c46b316 : q11EdgeS003G018082P01AtanH1 = N3.frac (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanH1_exact : hsum (-q11EdgeS003G018082P01AtanDown ^ 2) 1 5 = q11EdgeS003G018082P01AtanH1 := by
  have hBridge1 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge8 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (-11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P01AtanH1 = N3.frac (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f23032d8c46b316
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P01AtanH2 = N3.frac (1216107843357218705715044388413156830387310648881101909943423239747967775893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_52b8d419564d3a24
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11582277259347392434225 : Int) * (1216107843357218705715044388413156830387310648881101909943423239747967775893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-2817059643806063018535350231299464528458048245405810748453049446288106918695156923690265708627585 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH2) = N3.frac (-2817059643806063018535350231299464528458048245405810748453049446288106918695156923690265708627585) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-2817059643806063018535350231299464528458048245405810748453049446288106918695156923690265708627585 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH2)) = N3.frac (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH2)) = q11EdgeS003G018082P01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P01AtanDown ^ 2) 1 4 q11EdgeS003G018082P01AtanH2 q11EdgeS003G018082P01AtanH1 q11EdgeS003G018082P01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_125e8fe1aa7b465b : q11EdgeS003G018082P01AtanH0 = N3.frac (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanH0_exact : hsum (-q11EdgeS003G018082P01AtanDown ^ 2) 0 6 = q11EdgeS003G018082P01AtanH0 := by
  have hBridge1 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge8 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (-11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS003G018082P01AtanH0 = N3.frac (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_125e8fe1aa7b465b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS003G018082P01AtanH1 = N3.frac (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1f23032d8c46b316
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-11582277259347392434225 : Int) * (490595945653924166014714663893867073944766696418980979109313561960644649736632810131613976373721471 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-5682218264875475071924402836447169744378235929860370706160057936623820290282936244542888732586541100643826729132837744975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH1) = N3.frac (-5682218264875475071924402836447169744378235929860370706160057936623820290282936244542888732586541100643826729132837744975) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-5682218264875475071924402836447169744378235929860370706160057936623820290282936244542888732586541100643826729132837744975 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH1)) = N3.frac (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS003G018082P01AtanDown ^ 2)) * q11EdgeS003G018082P01AtanH1)) = q11EdgeS003G018082P01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS003G018082P01AtanDown ^ 2) 0 5 q11EdgeS003G018082P01AtanH1 q11EdgeS003G018082P01AtanH0 q11EdgeS003G018082P01AtanH1_exact hBridge33
theorem q11EdgeS003G018082P01AtanP0_exact : (q11EdgeS003G018082P01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS003G018082P01AtanP0 := by
  have hBridge1 : q11EdgeS003G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS003G018082P01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d3d4d85e426fa24 : q11EdgeS003G018082P01AtanP1 = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanP1_exact : (q11EdgeS003G018082P01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS003G018082P01AtanP1 := by
  have hBridge1 : q11EdgeS003G018082P01AtanP1 = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d3d4d85e426fa24
  have hBridge2 : q11EdgeS003G018082P01AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge10 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (11582277259347392434225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01AtanP0 * (q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11582277259347392434225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (11582277259347392434225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P01AtanP0 * (q11EdgeS003G018082P01AtanDown ^ 2)) = q11EdgeS003G018082P01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01AtanDown ^ 2) 0 q11EdgeS003G018082P01AtanP0 q11EdgeS003G018082P01AtanP1 q11EdgeS003G018082P01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_1a76d91663d5a6a9 : q11EdgeS003G018082P01AtanP2 = N3.frac (134149146512395744062866423081906770951350625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanP2_exact : (q11EdgeS003G018082P01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS003G018082P01AtanP2 := by
  have hBridge1 : q11EdgeS003G018082P01AtanP2 = N3.frac (134149146512395744062866423081906770951350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a76d91663d5a6a9
  have hBridge2 : q11EdgeS003G018082P01AtanP1 = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d3d4d85e426fa24
  have hBridge3 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge10 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11582277259347392434225 : Int) * (11582277259347392434225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (134149146512395744062866423081906770951350625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01AtanP1 * (q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (134149146512395744062866423081906770951350625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (134149146512395744062866423081906770951350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (134149146512395744062866423081906770951350625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P01AtanP1 * (q11EdgeS003G018082P01AtanDown ^ 2)) = q11EdgeS003G018082P01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01AtanDown ^ 2) 1 q11EdgeS003G018082P01AtanP1 q11EdgeS003G018082P01AtanP2 q11EdgeS003G018082P01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_9d7ab5cb90f91405 : q11EdgeS003G018082P01AtanP3 = N3.frac (1553752609011382786623869365082770745693392458988236087670225140625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanP3_exact : (q11EdgeS003G018082P01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS003G018082P01AtanP3 := by
  have hBridge1 : q11EdgeS003G018082P01AtanP3 = N3.frac (1553752609011382786623869365082770745693392458988236087670225140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d7ab5cb90f91405
  have hBridge2 : q11EdgeS003G018082P01AtanP2 = N3.frac (134149146512395744062866423081906770951350625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_1a76d91663d5a6a9
  have hBridge3 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge10 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (134149146512395744062866423081906770951350625 : Int) * (11582277259347392434225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1553752609011382786623869365082770745693392458988236087670225140625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01AtanP2 * (q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (1553752609011382786623869365082770745693392458988236087670225140625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1553752609011382786623869365082770745693392458988236087670225140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1553752609011382786623869365082770745693392458988236087670225140625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P01AtanP2 * (q11EdgeS003G018082P01AtanDown ^ 2)) = q11EdgeS003G018082P01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01AtanDown ^ 2) 2 q11EdgeS003G018082P01AtanP2 q11EdgeS003G018082P01AtanP3 q11EdgeS003G018082P01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_8141a0f2bacae6cb : q11EdgeS003G018082P01AtanP4 = N3.frac (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanP4_exact : (q11EdgeS003G018082P01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS003G018082P01AtanP4 := by
  have hBridge1 : q11EdgeS003G018082P01AtanP4 = N3.frac (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8141a0f2bacae6cb
  have hBridge2 : q11EdgeS003G018082P01AtanP3 = N3.frac (1553752609011382786623869365082770745693392458988236087670225140625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_9d7ab5cb90f91405
  have hBridge3 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge10 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1553752609011382786623869365082770745693392458988236087670225140625 : Int) * (11582277259347392434225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01AtanP3 * (q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P01AtanP3 * (q11EdgeS003G018082P01AtanDown ^ 2)) = q11EdgeS003G018082P01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01AtanDown ^ 2) 3 q11EdgeS003G018082P01AtanP3 q11EdgeS003G018082P01AtanP4 q11EdgeS003G018082P01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_64504e950042b17f : q11EdgeS003G018082P01AtanP5 = N3.frac (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanP5_exact : (q11EdgeS003G018082P01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS003G018082P01AtanP5 := by
  have hBridge1 : q11EdgeS003G018082P01AtanP5 = N3.frac (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64504e950042b17f
  have hBridge2 : q11EdgeS003G018082P01AtanP4 = N3.frac (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_8141a0f2bacae6cb
  have hBridge3 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge10 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17995993510004219222685600470763474008779560612255583028572160752805764567530511687890625 : Int) * (11582277259347392434225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01AtanP4 * (q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P01AtanP4 * (q11EdgeS003G018082P01AtanDown ^ 2)) = q11EdgeS003G018082P01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01AtanDown ^ 2) 4 q11EdgeS003G018082P01AtanP4 q11EdgeS003G018082P01AtanP5 q11EdgeS003G018082P01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_732b329bdadd83e0 : q11EdgeS003G018082P01AtanP6 = N3.frac (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanP6_exact : (q11EdgeS003G018082P01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS003G018082P01AtanP6 := by
  have hBridge1 : q11EdgeS003G018082P01AtanP6 = N3.frac (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_732b329bdadd83e0
  have hBridge2 : q11EdgeS003G018082P01AtanP5 = N3.frac (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_64504e950042b17f
  have hBridge3 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-107620988935 : Int) * (-107620988935 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (11582277259347392434225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS003G018082P01AtanDown ^ 2) = (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanDown) := pow_two q11EdgeS003G018082P01AtanDown
  have hBridge10 : (q11EdgeS003G018082P01AtanDown ^ 2) = N3.frac (11582277259347392434225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (208434586390285129288699754845072767469119400403467406590135083083856808044601818363015970469013012674306640625 : Int) * (11582277259347392434225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS003G018082P01AtanP5 * (q11EdgeS003G018082P01AtanDown ^ 2)) = N3.frac (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS003G018082P01AtanP5 * (q11EdgeS003G018082P01AtanDown ^ 2)) = q11EdgeS003G018082P01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS003G018082P01AtanDown ^ 2) 5 q11EdgeS003G018082P01AtanP5 q11EdgeS003G018082P01AtanP6 q11EdgeS003G018082P01AtanP5_exact hBridge19
def q11EdgeS003G018082P01AtanSeries : QI := ⟨((-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915 : Rat) / (9009 * 2 ^ 520)), ((-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS003G018082P01AtanShifted : QI := ⟨((2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082P01AtanPositive : QI := ⟨((20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS003G018082P01AtanValue : QI := ⟨((24453612441 : Rat) / 17179869184), ((782515598113 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_e4f991baf26ab82d : q11EdgeS003G018082P01AtanSeries.lo = N3.frac (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a15813ae68f9a2c8 : q11EdgeS003G018082P01AtanSeries.hi = N3.frac (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanSeries_exact : atser q11EdgeS003G018082P01AtanRatio = q11EdgeS003G018082P01AtanSeries := by
  refine q11Atser082_exact q11EdgeS003G018082P01AtanRatio q11EdgeS003G018082P01AtanDown q11EdgeS003G018082P01AtanUp q11EdgeS003G018082P01AtanH0 q11EdgeS003G018082P01AtanP6 q11EdgeS003G018082P01AtanSeries
    q11EdgeS003G018082P01AtanDown_exact q11EdgeS003G018082P01AtanUp_exact q11EdgeS003G018082P01AtanH0_exact q11EdgeS003G018082P01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P01AtanDown = N3.frac (-107620988935) (1099511627776) := rfl
  have hBridge5 : q11EdgeS003G018082P01AtanUp = N3.frac (-53810494467) (549755813888) := rfl
  have hBridge6 : q11EdgeS003G018082P01AtanH0 = N3.frac (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_125e8fe1aa7b465b
  have hBridge7 : q11EdgeS003G018082P01AtanP6 = N3.frac (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_732b329bdadd83e0
  have hInt8 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : (-107620988935 : Int) * 1 < (0 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 107620988934 rfl
  have hBridge11 : q11EdgeS003G018082P01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-107620988935 : Int) * (1783816947249352177559627583361640059166107878500791523685486876146044981767388011633801341090548976084437071447981175164593 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-191976143941988009387062835451683854910968441319150008959297573517801222426800341943892985401494132188258781692006986480476960056778455 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanH0) = N3.frac (-191976143941988009387062835451683854910968441319150008959297573517801222426800341943892985401494132188258781692006986480476960056778455) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS003G018082P01AtanDown) = N3.frac (107620988935) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-107620988935) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (107620988935 : Int) * (2414147170009678949829184223176381633478567182487150749119961296046025131211393534883961269469054403566481722709751207875801025390625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (259812905871073222102469055422541938329934104306103776550716315629397529896833306763677332290497657291141354016625872959404467007826107177734375 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS003G018082P01AtanDown) * q11EdgeS003G018082P01AtanP6) = N3.frac (259812905871073222102469055422541938329934104306103776550716315629397529896833306763677332290497657291141354016625872959404467007826107177734375) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (259812905871073222102469055422541938329934104306103776550716315629397529896833306763677332290497657291141354016625872959404467007826107177734375 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (259812905871073222102469055422541938329934104306103776550716315629397529896833306763677332290497657291141354016625872959404467007826107177734375 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS003G018082P01AtanDown) * q11EdgeS003G018082P01AtanP6) / (13 : Rat)) = N3.frac (259812905871073222102469055422541938329934104306103776550716315629397529896833306763677332290497657291141354016625872959404467007826107177734375) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-191976143941988009387062835451683854910968441319150008959297573517801222426800341943892985401494132188258781692006986480476960056778455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (259812905871073222102469055422541938329934104306103776550716315629397529896833306763677332290497657291141354016625872959404467007826107177734375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanH0) - (((-q11EdgeS003G018082P01AtanDown) * q11EdgeS003G018082P01AtanP6) / (13 : Rat))) = N3.frac (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-191976143941988009387062835451683854910968441319150008959297573517801222426800341943892985401494132188258781692006986480476960056778455 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (259812905871073222102469055422541938329934104306103776550716315629397529896833306763677332290497657291141354016625872959404467007826107177734375 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3017103923099630411116277303018717816536651257533431369408046882843808225770826567521250680886233717186432419046693774705034781081737283483307385862848609173165 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanH0) + (((-q11EdgeS003G018082P01AtanDown) * q11EdgeS003G018082P01AtanP6) / (13 : Rat))) = N3.frac (-3017103923099630411116277303018717816536651257533431369408046882843808225770826567521250680886233717186432419046693774705034781081737283483307385862848609173165) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((-53810494467 : Int) * 1099511627776 - (-107620988935 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge44 : (q11EdgeS003G018082P01AtanUp - q11EdgeS003G018082P01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-3017103923099630411116277303018717816536651257533431369408046882843808225770826567521250680886233717186432419046693774705034781081737283483307385862848609173165 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanH0) + (((-q11EdgeS003G018082P01AtanDown) * q11EdgeS003G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P01AtanUp - q11EdgeS003G018082P01AtanDown)) = N3.frac (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS003G018082P01AtanSeries.lo = N3.frac (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4f991baf26ab82d
  have hBridge53 : q11EdgeS003G018082P01AtanSeries.hi = N3.frac (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a15813ae68f9a2c8
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanH0) - (((-q11EdgeS003G018082P01AtanDown) * q11EdgeS003G018082P01AtanP6) / (13 : Rat))) = q11EdgeS003G018082P01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS003G018082P01AtanDown * q11EdgeS003G018082P01AtanH0) + (((-q11EdgeS003G018082P01AtanDown) * q11EdgeS003G018082P01AtanP6) / (13 : Rat))) + (q11EdgeS003G018082P01AtanUp - q11EdgeS003G018082P01AtanDown)) = q11EdgeS003G018082P01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_008842642b62b5a5 : q11EdgeS003G018082P01AtanShifted.lo = N3.frac (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4ab081fe2cb2dfb : q11EdgeS003G018082P01AtanShifted.hi = N3.frac (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanShifted_exact : atanS q11EdgeS003G018082P01AtanReduced = q11EdgeS003G018082P01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS003G018082P01AtanReduced q11EdgeS003G018082P01AtanRatio q11EdgeS003G018082P01AtanIndex q11EdgeS003G018082P01AtanSeries q11EdgeS003G018082P01AtanShifted
    q11EdgeS003G018082P01AtanIndex_exact q11EdgeS003G018082P01AtanRatio_exact q11EdgeS003G018082P01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS003G018082P01AtanSeries.lo = N3.frac (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e4f991baf26ab82d
  have hBridge9 : q11EdgeS003G018082P01AtanSeries.hi = N3.frac (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a15813ae68f9a2c8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3017103923099990511803814610504551838647466900659956658076615142678107518584288912497687691849408173968987048799699296621701824541659018074580232847396949016915 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS003G018082P01AtanSeries.lo) = N3.frac (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-3017103923071506578426480529006201007093444622284942248740778157745718080721561593526223412414569879503933419878514893882562028816072192670412677700524240977581 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS003G018082P01AtanSeries.hi) = N3.frac (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS003G018082P01AtanShifted.lo = N3.frac (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_008842642b62b5a5
  have hBridge21 : q11EdgeS003G018082P01AtanShifted.hi = N3.frac (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4ab081fe2cb2dfb
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS003G018082P01AtanSeries.lo) = q11EdgeS003G018082P01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS003G018082P01AtanSeries.hi) = q11EdgeS003G018082P01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS003G018082P01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5540f6787ef57380 : q11EdgeS003G018082P01AtanPositive.lo = N3.frac (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f60bbb0ec0db0329 : q11EdgeS003G018082P01AtanPositive.hi = N3.frac (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS003G018082P01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS003G018082P01AtanPositive_exact : atanP q11EdgeS003G018082P01AtanMagnitude = q11EdgeS003G018082P01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS003G018082P01AtanMagnitude q11EdgeS003G018082P01AtanReduced q11EdgeS003G018082P01AtanShifted q11EdgeS003G018082P01AtanPositive
    q11EdgeS003G018082P01AtanReduced_exact q11EdgeS003G018082P01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P01AtanMagnitude = N3.frac (5055922057217180750863) (750732663675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt7 : (1 : Int) * 750732663675000000000 < (5055922057217180750863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4305189393542180750862 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS003G018082P01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS003G018082P01AtanShifted.lo = N3.frac (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_008842642b62b5a5
  have hBridge24 : q11EdgeS003G018082P01AtanShifted.hi = N3.frac (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4ab081fe2cb2dfb
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2173540185731582913198128464361676138555738502723255078192835453703398831961650557270635348310775996878235031947069126887836990179901337074122435049278642539244855767108316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P01AtanShifted.hi) = N3.frac (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2173540185718000715322543364369654818939280457396097732978841748167805572009123491862278282168661463530806820389726861365390234677719007679675114522792171704779123468793909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P01AtanShifted.lo) = N3.frac (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS003G018082P01AtanPositive.lo = N3.frac (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5540f6787ef57380
  have hBridge46 : q11EdgeS003G018082P01AtanPositive.hi = N3.frac (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f60bbb0ec0db0329
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS003G018082P01AtanShifted.hi) = q11EdgeS003G018082P01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS003G018082P01AtanShifted.lo) = q11EdgeS003G018082P01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS003G018082P01AtanValue_exact : atanI q11EdgeS003G018082P01AtanArgument = q11EdgeS003G018082P01AtanValue := by
  refine q11AtanI082_exact q11EdgeS003G018082P01AtanArgument q11EdgeS003G018082P01AtanMagnitude q11EdgeS003G018082P01AtanPositive q11EdgeS003G018082P01AtanValue
    q11EdgeS003G018082P01AtanMagnitude_exact q11EdgeS003G018082P01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P01AtanArgument = N3.frac (5055922057217180750863) (750732663675000000000) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (750732663675000000000 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 750732663674999999999 rfl
  have hInt7 : (0 : Int) * 750732663675000000000 ≤ (5055922057217180750863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5055922057217180750863 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS003G018082P01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS003G018082P01AtanPositive.lo = N3.frac (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5540f6787ef57380
  have hBridge10 : q11EdgeS003G018082P01AtanPositive.hi = N3.frac (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f60bbb0ec0db0329
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1565031196224 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10877264641136245742039735502141005807974554197182791184185284102684853919001913645385424663755156917649533345766615111617717237262975638796275184890941865672957197164899991552 rfl
  have hInt13 : (20987832792728914016774840163503722318373694311208671479694946872969218322223051095337970599389111354608441794050783967522392225279830758332981336929336301604240063965037695377 : Int) * 1099511627776 < ((1565031196224 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3867723352131925311434677487218914573185309899218194160042201864904180766902942887086265467126878358236635722885979228243301894847965114212443167635402326327042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS003G018082P01AtanPositive.lo) = N3.frac (1565031196224) 1099511627776 := root129_rdn_cert (1565031196224 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1565031196226 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 11066061223889805859283720682248713675574674329008990744779899186562579312256246589200650087739023756701160070190330948045854906314187191534209993406119462813317128443444330495 rfl
  have hInt17 : (20987832792742496214724150203462084493257524421482628426814739898986816508896715590584272838960750170618228456262536409424269826125276059426733753116377476203749388025983823471 : Int) * 1099511627776 ≤ (1565031196226 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3678926769378365194190692307111206705585189767391994599447586781026455373648609943271040043143011519185008998462263391815164225796753561474508359120224729186682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS003G018082P01AtanPositive.hi) = N3.frac (1565031196226) 1099511627776 := root129_rup_cert (1565031196226 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS003G018082P01AtanValue.lo = N3.frac (24453612441) (17179869184) := rfl
  have hBridge20 : q11EdgeS003G018082P01AtanValue.hi = N3.frac (782515598113) (549755813888) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1565031196224 : Int) * 17179869184 = (24453612441 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS003G018082P01AtanPositive.lo) = q11EdgeS003G018082P01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1565031196226 : Int) * 549755813888 = (782515598113 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS003G018082P01AtanPositive.hi) = q11EdgeS003G018082P01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS003G018082P01 : EV := ⟨⟨((-197885598789 : Rat) / 1099511627776), ((-98942799393 : Rat) / 549755813888)⟩, ⟨((1535191429875 : Rat) / 2199023255552), ((1535191429877 : Rat) / 2199023255552)⟩, ⟨((24453612441 : Rat) / 17179869184), ((782515598113 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS003G018082P01AtU_exact : edge q11EdgeS003G018082P01U q11EdgeS003G018082Y = q11EdgeS003G018082P01 := by
  refine q11Edge082_exact q11EdgeS003G018082P01U q11EdgeS003G018082Y q11EdgeS003G018082P01LogArgument q11EdgeS003G018082P01AtanArgument q11EdgeS003G018082P01LogValue q11EdgeS003G018082P01AtanValue q11EdgeS003G018082P01
    q11EdgeS003G018082P01LogArgument_exact q11EdgeS003G018082P01AtanArgument_exact q11EdgeS003G018082P01LogValue_exact q11EdgeS003G018082P01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS003G018082P01U = N3.frac (5055922057217180750863) (2542989228451674122500) := rfl
  have hBridge5 : q11EdgeS003G018082Y = N3.frac (300293065470000000) (1017195691380669649) := rfl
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
  have hInt17 : 0 < (2542989228451674122500 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2542989228451674122499 rfl
  have hInt18 : (0 : Int) * 2542989228451674122500 ≤ (5055922057217180750863 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 5055922057217180750863 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS003G018082P01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (1017195691380669649 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1017195691380669648 rfl
  have hInt22 : (0 : Int) * 1017195691380669649 ≤ (300293065470000000 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 300293065470000000 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS003G018082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS003G018082P01LogValue.lo = N3.frac (1535191429875) (1099511627776) := rfl
  have hBridge25 : q11EdgeS003G018082P01LogValue.hi = N3.frac (1535191429877) (1099511627776) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (1535191429875 : Int) * (2199023255552 : Int) = (1535191429875 : Int) * 2 * 1099511627776 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.lo) = N3.frac (1535191429875) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (1535191429877 : Int) * (2199023255552 : Int) = (1535191429877 : Int) * 2 * 1099511627776 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.hi) = N3.frac (1535191429877) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS003G018082P01AtanValue.lo = N3.frac (24453612441) (17179869184) := rfl
  have hBridge37 : q11EdgeS003G018082P01AtanValue.hi = N3.frac (782515598113) (549755813888) := rfl
  have hInt38 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((1535191429875 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-663831825677 : Int) * 2199023255552 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.lo) - (1 : Rat)) = N3.frac (-663831825677) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (5055922057217180750863 : Int) * (-663831825677 : Int) * (5592092451983469093164542853120000 : Int) = (-3356281969723094751936286983309251 : Int) * 2542989228451674122500 * 2199023255552 := rfl
  have hBridge47 : (q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.lo) - (1 : Rat))) = N3.frac (-3356281969723094751936286983309251) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (136525694628502663407337472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (300293065470000000 : Int) * (24453612441 : Int) * (136525694628502663407337472 : Int) = (57369142513462652439609375 : Int) * 1017195691380669649 * 17179869184 := rfl
  have hBridge52 : (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.lo) = N3.frac (57369142513462652439609375) (136525694628502663407337472) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (136525694628502663407337472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (5592092451983469093164542853120000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-3356281969723094751936286983309251 : Int) * 136525694628502663407337472 + (57369142513462652439609375 : Int) * 5592092451983469093164542853120000) * (5592092451983469093164542853120000 : Int) = (-1006441892371664508009886983309251 : Int) * 5592092451983469093164542853120000 * 136525694628502663407337472 := rfl
  have hBridge57 : ((q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.lo)) = N3.frac (-1006441892371664508009886983309251) (5592092451983469093164542853120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((1535191429877 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-663831825675 : Int) * 2199023255552 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.hi) - (1 : Rat)) = N3.frac (-663831825675) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2542989228451674122500 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (223683698079338763726581714124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (5055922057217180750863 : Int) * (-663831825675 : Int) * (223683698079338763726581714124800 : Int) = (-134251278788519316312874104872301 : Int) * 2542989228451674122500 * 2199023255552 := rfl
  have hBridge67 : (q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.hi) - (1 : Rat))) = N3.frac (-134251278788519316312874104872301) (223683698079338763726581714124800) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (1017195691380669649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (300293065470000000 : Int) * (782515598113 : Int) * (4368822228112085229034799104 : Int) = (1835812560433150917641484375 : Int) * 1017195691380669649 * 549755813888 := rfl
  have hBridge72 : (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.hi) = N3.frac (1835812560433150917641484375) (4368822228112085229034799104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (223683698079338763726581714124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (4368822228112085229034799104 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (223683698079338763726581714124800 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-134251278788519316312874104872301 : Int) * 4368822228112085229034799104 + (1835812560433150917641484375 : Int) * 223683698079338763726581714124800) * (223683698079338763726581714124800 : Int) = (-40257675694341989329630104872301 : Int) * 223683698079338763726581714124800 * 4368822228112085229034799104 := rfl
  have hBridge77 : ((q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.hi)) = N3.frac (-40257675694341989329630104872301) (223683698079338763726581714124800) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (5592092451983469093164542853120000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-197885598789 : Int) * 5592092451983469093164542853120000 ≤ (-1006441892371664508009886983309251 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 669371849823362072952966662324224 rfl
  have hInt80 : (-1006441892371664508009886983309251 : Int) * 1099511627776 < ((-197885598789 : Int)+1) * 5592092451983469093164542853120000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 4922720602160107020211576190795775 rfl
  have hBridge81 : (rdn ((q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.lo))) = N3.frac (-197885598789) 1099511627776 := root129_rdn_cert (-197885598789 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (223683698079338763726581714124800 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-197885598786 : Int)-1) * 223683698079338763726581714124800 < (-40257675694341989329630104872301 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 156201372007318412153642521985023 rfl
  have hInt84 : (-40257675694341989329630104872301 : Int) * 1099511627776 ≤ (-197885598786 : Int) * 223683698079338763726581714124800 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 67482326072020351572939192139776 rfl
  have hBridge85 : (rup ((q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.hi))) = N3.frac (-197885598786) 1099511627776 := root129_rup_cert (-197885598786 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS003G018082P01.g.lo = N3.frac (-197885598789) (1099511627776) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-197885598789 : Int) * 1099511627776 = (-197885598789 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.lo) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.lo))) = q11EdgeS003G018082P01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS003G018082P01.g.hi = N3.frac (-98942799393) (549755813888) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-197885598786 : Int) * 549755813888 = (-98942799393 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS003G018082P01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.hi) - (1 : Rat))) + (q11EdgeS003G018082Y * q11EdgeS003G018082P01AtanValue.hi))) = q11EdgeS003G018082P01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS003G018082P01.l.lo = N3.frac (1535191429875) (2199023255552) := rfl
  have hInt97 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1535191429875 : Int) * 2199023255552 = (1535191429875 : Int) * 2199023255552 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.lo) = q11EdgeS003G018082P01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS003G018082P01.l.hi = N3.frac (1535191429877) (2199023255552) := rfl
  have hInt102 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (2199023255552 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1535191429877 : Int) * 2199023255552 = (1535191429877 : Int) * 2199023255552 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS003G018082P01LogValue.hi) = q11EdgeS003G018082P01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS003G018082P01.a.lo = N3.frac (24453612441) (17179869184) := rfl
  have hInt107 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (17179869184 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (24453612441 : Int) * 17179869184 = (24453612441 : Int) * 17179869184 := rfl
  have hBridge110 : q11EdgeS003G018082P01AtanValue.lo = q11EdgeS003G018082P01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS003G018082P01.a.hi = N3.frac (782515598113) (549755813888) := rfl
  have hInt112 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (782515598113 : Int) * 549755813888 = (782515598113 : Int) * 549755813888 := rfl
  have hBridge115 : q11EdgeS003G018082P01AtanValue.hi = q11EdgeS003G018082P01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS003G018082P01_exact : edge (q11EdgeS003G018082X - pinnedEdge 1) q11EdgeS003G018082Y = q11EdgeS003G018082P01 := by
  rw [q11EdgeS003G018082P01U_exact]
  exact q11EdgeS003G018082P01AtU_exact

end Li2Lean.P0.Q11Data
end
