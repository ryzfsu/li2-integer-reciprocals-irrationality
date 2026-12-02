/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S000G032.Coordinates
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
def q11EdgeS000G032082P06U : Rat := ((3351414227897823 : Rat) / 2385667853775625)
def q11EdgeS000G032082P06LogArgument : Rat := ((11250507422341789099050204701829 : Rat) / 5691411108538396866567844140625)
def q11EdgeS000G032082P06AtanArgument : Rat := ((1117138075965941 : Rat) / 45375097656250)
theorem q11EdgeS000G032082P06U_exact : q11EdgeS000G032082X - pinnedEdge 6 = q11EdgeS000G032082P06U := by
  have hBridge1 : q11EdgeS000G032082X = N3.frac (5737082081673448) (2385667853775625) := rfl
  have hBridge2 : pinnedEdge 6 = N3.frac (32) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (32 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((5737082081673448 : Int) * 32 - (32 : Int) * 2385667853775625) * (2385667853775625 : Int) = (3351414227897823 : Int) * 2385667853775625 * 32 := rfl
  have hBridge7 : (q11EdgeS000G032082X - pinnedEdge 6) = N3.frac (3351414227897823) (2385667853775625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS000G032082P06U = N3.frac (3351414227897823) (2385667853775625) := rfl
  have hInt9 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3351414227897823 : Int) * 2385667853775625 = (3351414227897823 : Int) * 2385667853775625 := rfl
  have hBridge12 : (q11EdgeS000G032082X - pinnedEdge 6) = q11EdgeS000G032082P06U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS000G032082P06LogArgument_exact : q11EdgeS000G032082P06U ^ 2 + q11EdgeS000G032082Y ^ 2 = q11EdgeS000G032082P06LogArgument := by
  have hBridge1 : q11EdgeS000G032082P06U = N3.frac (3351414227897823) (2385667853775625) := rfl
  have hInt2 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (3351414227897823 : Int) * (3351414227897823 : Int) * (5691411108538396866567844140625 : Int) = (11231977326955961080861728139329 : Int) * 2385667853775625 * 2385667853775625 := rfl
  have hBridge6 : (q11EdgeS000G032082P06U * q11EdgeS000G032082P06U) = N3.frac (11231977326955961080861728139329) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06U ^ 2) = (q11EdgeS000G032082P06U * q11EdgeS000G032082P06U) := pow_two q11EdgeS000G032082P06U
  have hBridge8 : (q11EdgeS000G032082P06U ^ 2) = N3.frac (11231977326955961080861728139329) (5691411108538396866567844140625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt10 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (217800468750 : Int) * (217800468750 : Int) * (14570012437858295978413681 : Int) = (47437044187719726562500 : Int) * 3817068566041 * 3817068566041 := rfl
  have hBridge14 : (q11EdgeS000G032082Y * q11EdgeS000G032082Y) = N3.frac (47437044187719726562500) (14570012437858295978413681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS000G032082Y ^ 2) = (q11EdgeS000G032082Y * q11EdgeS000G032082Y) := pow_two q11EdgeS000G032082Y
  have hBridge16 : (q11EdgeS000G032082Y ^ 2) = N3.frac (47437044187719726562500) (14570012437858295978413681) := hBridge15.trans hBridge14
  have hInt17 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (14570012437858295978413681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : ((11231977326955961080861728139329 : Int) * 14570012437858295978413681 + (47437044187719726562500 : Int) * 5691411108538396866567844140625) * (5691411108538396866567844140625 : Int) = (11250507422341789099050204701829 : Int) * 5691411108538396866567844140625 * 14570012437858295978413681 := rfl
  have hBridge21 : ((q11EdgeS000G032082P06U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = N3.frac (11250507422341789099050204701829) (5691411108538396866567844140625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS000G032082P06LogArgument = N3.frac (11250507422341789099050204701829) (5691411108538396866567844140625) := rfl
  have hInt23 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (11250507422341789099050204701829 : Int) * 5691411108538396866567844140625 = (11250507422341789099050204701829 : Int) * 5691411108538396866567844140625 := rfl
  have hBridge26 : ((q11EdgeS000G032082P06U ^ 2) + (q11EdgeS000G032082Y ^ 2)) = q11EdgeS000G032082P06LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS000G032082P06AtanArgument_exact : q11EdgeS000G032082P06U / q11EdgeS000G032082Y = q11EdgeS000G032082P06AtanArgument := by
  have hBridge1 : q11EdgeS000G032082P06U = N3.frac (3351414227897823) (2385667853775625) := rfl
  have hBridge2 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
  have hInt3 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (45375097656250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (217800468750 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (3351414227897823 : Int) * 3817068566041 * (45375097656250 : Int) = (1117138075965941 : Int) * 2385667853775625 * (217800468750 : Int) := rfl
  have hBridge8 : (q11EdgeS000G032082P06U / q11EdgeS000G032082Y) = N3.frac (1117138075965941) (45375097656250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS000G032082P06AtanArgument = N3.frac (1117138075965941) (45375097656250) := rfl
  have hInt10 : (45375097656250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (45375097656250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1117138075965941 : Int) * 45375097656250 = (1117138075965941 : Int) * 45375097656250 := rfl
  have hBridge13 : (q11EdgeS000G032082P06U / q11EdgeS000G032082Y) = q11EdgeS000G032082P06AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS000G032082P06LogK : Int := 1
def q11EdgeS000G032082P06LogDown : Rat := ((1086730820647 : Rat) / 1099511627776)
def q11EdgeS000G032082P06LogUp : Rat := ((135841352581 : Rat) / 137438953472)
def q11EdgeS000G032082P06LogY : Rat := ((-12780807129 : Rat) / 2186242448423)
theorem q11EdgeS000G032082P06LogK_exact : logRed q11EdgeS000G032082P06LogArgument = q11EdgeS000G032082P06LogK := by
  have hBridge1 : q11EdgeS000G032082P06LogArgument = N3.frac (11250507422341789099050204701829) (5691411108538396866567844140625) := rfl
  have hInt2 : (5691411108538396866567844140625 : Nat) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.natNe0 _ rfl
  have hInt3 : (-1152086778760598179716857578981 : Int) * 11250507422341789099050204701829 + (2277389668123375532993183585242 : Int) * 5691411108538396866567844140625 = 1 := rfl
  have hBridge4 : q11EdgeS000G032082P06LogArgument.num = (11250507422341789099050204701829 : Int) ∧ q11EdgeS000G032082P06LogArgument.den = (5691411108538396866567844140625 : Nat) := N3.canonical hInt2 (-1152086778760598179716857578981) (2277389668123375532993183585242) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 103 ≤ 11250507422341789099050204701829 := Nat.le_of_ble_eq_true rfl
  have hInt6 : (11250507422341789099050204701829 : Nat) < 2 ^ (103 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge7 : Nat.log2 11250507422341789099050204701829 = 103 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 102 ≤ 5691411108538396866567844140625 := Nat.le_of_ble_eq_true rfl
  have hInt9 : (5691411108538396866567844140625 : Nat) < 2 ^ (102 + 1) := Nat.le_of_ble_eq_true rfl
  have hBridge10 : Nat.log2 5691411108538396866567844140625 = 102 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt13 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (11382822217076793733135688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (11250507422341789099050204701829 : Int) * 1 * (11382822217076793733135688281250 : Int) = (11250507422341789099050204701829 : Int) * 5691411108538396866567844140625 * (2 : Int) := rfl
  have hBridge22 : (q11EdgeS000G032082P06LogArgument / pow2z (1 : Int)) = N3.frac (11250507422341789099050204701829) (11382822217076793733135688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (11382822217076793733135688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11382822217076793733135688281249 rfl
  have hInt40 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt41 : (11250507422341789099050204701829 : Int) * 3 ≤ (4 : Int) * 11382822217076793733135688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 11779766601281807635392139019513 rfl
  have hBridge42 : (q11EdgeS000G032082P06LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2 rfl
  have hInt44 : 0 < (11382822217076793733135688281250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11382822217076793733135688281249 rfl
  have hInt45 : (2 : Int) * 11382822217076793733135688281250 ≤ (11250507422341789099050204701829 : Int) * 3 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 10985877832871779830879237542987 rfl
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS000G032082P06LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (103 : Int) - 102 = 1 := rfl
  have he : (Nat.log2 q11EdgeS000G032082P06LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS000G032082P06LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 11250507422341789099050204701829 : Int) - (Nat.log2 5691411108538396866567844140625 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS000G032082P06LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS000G032082P06LogDown_exact : rdn (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK) = q11EdgeS000G032082P06LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogArgument = N3.frac (11250507422341789099050204701829) (5691411108538396866567844140625) := rfl
  have hInt10 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11382822217076793733135688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11250507422341789099050204701829 : Int) * 1 * (11382822217076793733135688281250 : Int) = (11250507422341789099050204701829 : Int) * 5691411108538396866567844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK) = N3.frac (11250507422341789099050204701829) (11382822217076793733135688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11382822217076793733135688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : (1086730820647 : Int) * 11382822217076793733135688281250 ≤ (11250507422341789099050204701829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 2222411094689824768019071433554 rfl
  have hInt18 : (11250507422341789099050204701829 : Int) * 1099511627776 < ((1086730820647 : Int)+1) * 11382822217076793733135688281250 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 9160411122386968965116616847695 rfl
  have hBridge19 : (rdn (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK)) = N3.frac (1086730820647) 1099511627776 := root129_rdn_cert (1086730820647 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P06LogDown = N3.frac (1086730820647) (1099511627776) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086730820647 : Int) * 1099511627776 = (1086730820647 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK)) = q11EdgeS000G032082P06LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P06LogUp_exact : rup (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK) = q11EdgeS000G032082P06LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hInt3 : ((2 : Int) ^ 1) = 2 := rfl
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS000G032082P06LogK = pow2z (1 : Int) := by simp only [q11EdgeS000G032082P06LogK]
  have hBridge8 : pow2z q11EdgeS000G032082P06LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogArgument = N3.frac (11250507422341789099050204701829) (5691411108538396866567844140625) := rfl
  have hInt10 : (5691411108538396866567844140625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (11382822217076793733135688281250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11250507422341789099050204701829 : Int) * 1 * (11382822217076793733135688281250 : Int) = (11250507422341789099050204701829 : Int) * 5691411108538396866567844140625 * (2 : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK) = N3.frac (11250507422341789099050204701829) (11382822217076793733135688281250) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (11382822217076793733135688281250 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt17 : ((1086730820648 : Int)-1) * 11382822217076793733135688281250 < (11250507422341789099050204701829 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2222411094689824768019071433553 rfl
  have hInt18 : (11250507422341789099050204701829 : Int) * 1099511627776 ≤ (1086730820648 : Int) * 11382822217076793733135688281250 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 9160411122386968965116616847696 rfl
  have hBridge19 : (rup (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK)) = N3.frac (1086730820648) 1099511627776 := root129_rup_cert (1086730820648 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS000G032082P06LogUp = N3.frac (135841352581) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1086730820648 : Int) * 137438953472 = (135841352581 : Int) * 1099511627776 := rfl
  have hBridge24 : (rup (q11EdgeS000G032082P06LogArgument / pow2z q11EdgeS000G032082P06LogK)) = q11EdgeS000G032082P06LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS000G032082P06LogY_exact : logCoordinate q11EdgeS000G032082P06LogDown = q11EdgeS000G032082P06LogY := by
  have hBridge1 : q11EdgeS000G032082P06LogDown = N3.frac (1086730820647) (1099511627776) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : ((1086730820647 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-12780807129 : Int) * 1099511627776 * 1 := rfl
  have hBridge7 : (q11EdgeS000G032082P06LogDown - (1 : Rat)) = N3.frac (-12780807129) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : ((1086730820647 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2186242448423 : Int) * 1099511627776 * 1 := rfl
  have hBridge13 : (q11EdgeS000G032082P06LogDown + (1 : Rat)) = N3.frac (2186242448423) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (-12780807129 : Int) * 1099511627776 * (2186242448423 : Int) = (-12780807129 : Int) * 1099511627776 * (2186242448423 : Int) := rfl
  have hBridge19 : ((q11EdgeS000G032082P06LogDown - (1 : Rat)) / (q11EdgeS000G032082P06LogDown + (1 : Rat))) = N3.frac (-12780807129) (2186242448423) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS000G032082P06LogDown = ((q11EdgeS000G032082P06LogDown - (1 : Rat)) / (q11EdgeS000G032082P06LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS000G032082P06LogDown = N3.frac (-12780807129) (2186242448423) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt23 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (-12780807129 : Int) * 2186242448423 = (-12780807129 : Int) * 2186242448423 := rfl
  have hBridge26 : logCoordinate q11EdgeS000G032082P06LogDown = q11EdgeS000G032082P06LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS000G032082P06LogH0 : Rat := ((960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228 : Rat) / 960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865)
def q11EdgeS000G032082P06LogH1 : Rat := ((200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529 : Rat) / 602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555)
def q11EdgeS000G032082P06LogH2 : Rat := ((8407972088271066071394055724150251138097391481790190673019768593519226450528 : Rat) / 42038834189182116039418369885821721344071798663975255852521114604295122589265)
def q11EdgeS000G032082P06LogH3 : Rat := ((251302910768839958522306959812520234574696092130135 : Rat) / 1759073615693706432918597550044701608395287358730157)
def q11EdgeS000G032082P06LogH4 : Rat := ((52577686617430350242059988 : Rat) / 473185948285372787703505971)
def q11EdgeS000G032082P06LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P06LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P06LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P06LogP1 : Rat := ((163349030868697222641 : Rat) / 4779656043286593815186929)
def q11EdgeS000G032082P06LogP2 : Rat := ((26682905885742598118837641084187123014881 : Rat) / 22845111892126057570371396753827293615523212451041)
def q11EdgeS000G032082P06LogP3 : Rat := ((4358626817196710467327740464247804956012836741593335213120721 : Rat) / 109191777114758742959528233469666808685900775750585080136418479491675643089)
def q11EdgeS000G032082P06LogP4 : Rat := ((711977466507396984656197097255649933580029671756658412094003552964706154947444161 : Rat) / 521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681)
def q11EdgeS000G032082P06LogP5 : Rat := ((116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201 : Rat) / 2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649)
def q11EdgeS000G032082P06LogP6 : Rat := ((18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841 : Rat) / 11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921)
theorem q11EdgeS000G032082P06LogH6_exact : hsum (q11EdgeS000G032082P06LogY ^ 2) 6 0 = q11EdgeS000G032082P06LogH6 := by
  have hBridge1 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt2 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge6 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge8 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge14 : (0 : Rat) = q11EdgeS000G032082P06LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS000G032082P06LogH5_exact : hsum (q11EdgeS000G032082P06LogY ^ 2) 5 1 = q11EdgeS000G032082P06LogH5 := by
  have hBridge1 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt2 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge6 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge8 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P06LogH6 = N3.frac (0) (1) := rfl
  have hInt19 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163349030868697222641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4779656043286593815186929 * 1 := rfl
  have hBridge23 : ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH6)) = q11EdgeS000G032082P06LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 5 0 q11EdgeS000G032082P06LogH6 q11EdgeS000G032082P06LogH5 q11EdgeS000G032082P06LogH6_exact hBridge32
theorem q11EdgeS000G032082P06LogH4_exact : hsum (q11EdgeS000G032082P06LogY ^ 2) 4 2 = q11EdgeS000G032082P06LogH4 := by
  have hBridge1 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt2 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge6 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge8 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogH4 = N3.frac (52577686617430350242059988) (473185948285372787703505971) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P06LogH5 = N3.frac (1) (11) := rfl
  have hInt19 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (52576216476152531967056219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163349030868697222641 : Int) * (1 : Int) * (52576216476152531967056219 : Int) = (163349030868697222641 : Int) * 4779656043286593815186929 * 11 := rfl
  have hBridge23 : ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH5) = N3.frac (163349030868697222641) (52576216476152531967056219) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (52576216476152531967056219 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (473185948285372787703505971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 52576216476152531967056219 + (163349030868697222641 : Int) * 9) * (473185948285372787703505971 : Int) = (52577686617430350242059988 : Int) * 9 * 52576216476152531967056219 := rfl
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH5)) = N3.frac (52577686617430350242059988) (473185948285372787703505971) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (473185948285372787703505971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (473185948285372787703505971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (52577686617430350242059988 : Int) * 473185948285372787703505971 = (52577686617430350242059988 : Int) * 473185948285372787703505971 := rfl
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH5)) = q11EdgeS000G032082P06LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 4 1 q11EdgeS000G032082P06LogH5 q11EdgeS000G032082P06LogH4 q11EdgeS000G032082P06LogH5_exact hBridge32
theorem q11EdgeS000G032082P06LogH3_exact : hsum (q11EdgeS000G032082P06LogY ^ 2) 3 3 = q11EdgeS000G032082P06LogH3 := by
  have hBridge1 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt2 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge6 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge8 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogH3 = N3.frac (251302910768839958522306959812520234574696092130135) (1759073615693706432918597550044701608395287358730157) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P06LogH4 = N3.frac (52577686617430350242059988) (473185948285372787703505971) := rfl
  have hInt19 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (473185948285372787703505971 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (251296230813386633274085364292100229770755336961451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163349030868697222641 : Int) * (52577686617430350242059988 : Int) * (251296230813386633274085364292100229770755336961451 : Int) = (954279350475035460227931488572114848679309812 : Int) * 4779656043286593815186929 * 473185948285372787703505971 := rfl
  have hBridge23 : ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH4) = N3.frac (954279350475035460227931488572114848679309812) (251296230813386633274085364292100229770755336961451) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (251296230813386633274085364292100229770755336961451 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1759073615693706432918597550044701608395287358730157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 251296230813386633274085364292100229770755336961451 + (954279350475035460227931488572114848679309812 : Int) * 7) * (1759073615693706432918597550044701608395287358730157 : Int) = (251302910768839958522306959812520234574696092130135 : Int) * 7 * 251296230813386633274085364292100229770755336961451 := rfl
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH4)) = N3.frac (251302910768839958522306959812520234574696092130135) (1759073615693706432918597550044701608395287358730157) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1759073615693706432918597550044701608395287358730157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1759073615693706432918597550044701608395287358730157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (251302910768839958522306959812520234574696092130135 : Int) * 1759073615693706432918597550044701608395287358730157 = (251302910768839958522306959812520234574696092130135 : Int) * 1759073615693706432918597550044701608395287358730157 := rfl
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH4)) = q11EdgeS000G032082P06LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 3 2 q11EdgeS000G032082P06LogH4 q11EdgeS000G032082P06LogH3 q11EdgeS000G032082P06LogH4_exact hBridge32
theorem q11EdgeS000G032082P06LogH2_exact : hsum (q11EdgeS000G032082P06LogY ^ 2) 2 4 = q11EdgeS000G032082P06LogH2 := by
  have hBridge1 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt2 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge6 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge8 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogH2 = N3.frac (8407972088271066071394055724150251138097391481790190673019768593519226450528) (42038834189182116039418369885821721344071798663975255852521114604295122589265) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P06LogH3 = N3.frac (251302910768839958522306959812520234574696092130135) (1759073615693706432918597550044701608395287358730157) := rfl
  have hInt19 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1759073615693706432918597550044701608395287358730157 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (8407766837836423207883673977164344268814359732795051170504222920859024517853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163349030868697222641 : Int) * (251302910768839958522306959812520234574696092130135 : Int) * (8407766837836423207883673977164344268814359732795051170504222920859024517853 : Int) = (41050086928572702076349397181373856606349799027900503109134532040386535 : Int) * 4779656043286593815186929 * 1759073615693706432918597550044701608395287358730157 := rfl
  have hBridge23 : ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH3) = N3.frac (41050086928572702076349397181373856606349799027900503109134532040386535) (8407766837836423207883673977164344268814359732795051170504222920859024517853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (8407766837836423207883673977164344268814359732795051170504222920859024517853 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (42038834189182116039418369885821721344071798663975255852521114604295122589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 8407766837836423207883673977164344268814359732795051170504222920859024517853 + (41050086928572702076349397181373856606349799027900503109134532040386535 : Int) * 5) * (42038834189182116039418369885821721344071798663975255852521114604295122589265 : Int) = (8407972088271066071394055724150251138097391481790190673019768593519226450528 : Int) * 5 * 8407766837836423207883673977164344268814359732795051170504222920859024517853 := rfl
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH3)) = N3.frac (8407972088271066071394055724150251138097391481790190673019768593519226450528) (42038834189182116039418369885821721344071798663975255852521114604295122589265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (42038834189182116039418369885821721344071798663975255852521114604295122589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (42038834189182116039418369885821721344071798663975255852521114604295122589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (8407972088271066071394055724150251138097391481790190673019768593519226450528 : Int) * 42038834189182116039418369885821721344071798663975255852521114604295122589265 = (8407972088271066071394055724150251138097391481790190673019768593519226450528 : Int) * 42038834189182116039418369885821721344071798663975255852521114604295122589265 := rfl
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH3)) = q11EdgeS000G032082P06LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 2 3 q11EdgeS000G032082P06LogH3 q11EdgeS000G032082P06LogH2 q11EdgeS000G032082P06LogH3_exact hBridge32
theorem q11EdgeS000G032082P06LogH1_exact : hsum (q11EdgeS000G032082P06LogY ^ 2) 1 5 = q11EdgeS000G032082P06LogH1 := by
  have hBridge1 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt2 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge6 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge8 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogH1 = N3.frac (200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529) (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P06LogH2 = N3.frac (8407972088271066071394055724150251138097391481790190673019768593519226450528) (42038834189182116039418369885821721344071798663975255852521114604295122589265) := rfl
  have hInt19 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (42038834189182116039418369885821721344071798663975255852521114604295122589265 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (200931167885047376031621649431636235218646052704399891000120231096348070642959338179011417366463717185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163349030868697222641 : Int) * (8407972088271066071394055724150251138097391481790190673019768593519226450528 : Int) * (200931167885047376031621649431636235218646052704399891000120231096348070642959338179011417366463717185 : Int) = (1373434092190135020952253738086114324310716137528543635150856534905925476722762677448418188004448 : Int) * 4779656043286593815186929 * 42038834189182116039418369885821721344071798663975255852521114604295122589265 := rfl
  have hBridge23 : ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH2) = N3.frac (1373434092190135020952253738086114324310716137528543635150856534905925476722762677448418188004448) (200931167885047376031621649431636235218646052704399891000120231096348070642959338179011417366463717185) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (200931167885047376031621649431636235218646052704399891000120231096348070642959338179011417366463717185 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 200931167885047376031621649431636235218646052704399891000120231096348070642959338179011417366463717185 + (1373434092190135020952253738086114324310716137528543635150856534905925476722762677448418188004448 : Int) * 3) * (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 : Int) = (200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529 : Int) * 3 * 200931167885047376031621649431636235218646052704399891000120231096348070642959338179011417366463717185 := rfl
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH2)) = N3.frac (200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529) (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529 : Int) * 602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 = (200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529 : Int) * 602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 := rfl
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH2)) = q11EdgeS000G032082P06LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 1 4 q11EdgeS000G032082P06LogH2 q11EdgeS000G032082P06LogH1 q11EdgeS000G032082P06LogH2_exact hBridge32
theorem q11EdgeS000G032082P06LogH0_exact : hsum (q11EdgeS000G032082P06LogY ^ 2) 0 6 = q11EdgeS000G032082P06LogH0 := by
  have hBridge1 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt2 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge6 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge8 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS000G032082P06LogH0 = N3.frac (960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228) (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865) := rfl
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS000G032082P06LogH1 = N3.frac (200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529) (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555) := rfl
  have hInt19 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (163349030868697222641 : Int) * (200935288187323946436684506192850493561618984852812476631025683665952788419389506467043762621027730529 : Int) * (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) = (10940861530907250575033872704776800048132498297738691722223919986294986648617978528841166057465254057234272335195221902363 : Int) * 4779656043286593815186929 * 602793503655142128094864948294908705655938158113199673000360693289044211928878014537034252099391151555 := rfl
  have hBridge23 : ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH1) = N3.frac (10940861530907250575033872704776800048132498297738691722223919986294986648617978528841166057465254057234272335195221902363) (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : ((1 : Int) * 960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 + (10940861530907250575033872704776800048132498297738691722223919986294986648617978528841166057465254057234272335195221902363 : Int) * 1) * (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) = (960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228 : Int) * 1 * 960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 := rfl
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH1)) = N3.frac (960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228) (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228 : Int) * 960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 = (960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228 : Int) * 960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 := rfl
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS000G032082P06LogY ^ 2) * q11EdgeS000G032082P06LogH1)) = q11EdgeS000G032082P06LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 0 5 q11EdgeS000G032082P06LogH1 q11EdgeS000G032082P06LogH0 q11EdgeS000G032082P06LogH1_exact hBridge32
theorem q11EdgeS000G032082P06LogP0_exact : (q11EdgeS000G032082P06LogY ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P06LogP0 := by
  have hBridge1 : q11EdgeS000G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P06LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS000G032082P06LogP1_exact : (q11EdgeS000G032082P06LogY ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P06LogP1 := by
  have hBridge1 : q11EdgeS000G032082P06LogP1 = N3.frac (163349030868697222641) (4779656043286593815186929) := rfl
  have hBridge2 : q11EdgeS000G032082P06LogP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt4 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge8 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge10 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) * (163349030868697222641 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 1 * 4779656043286593815186929 := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogP0 * (q11EdgeS000G032082P06LogY ^ 2)) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (163349030868697222641 : Int) * 4779656043286593815186929 = (163349030868697222641 : Int) * 4779656043286593815186929 := rfl
  have hBridge19 : (q11EdgeS000G032082P06LogP0 * (q11EdgeS000G032082P06LogY ^ 2)) = q11EdgeS000G032082P06LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 0 q11EdgeS000G032082P06LogP0 q11EdgeS000G032082P06LogP1 q11EdgeS000G032082P06LogP0_exact hBridge19
theorem q11EdgeS000G032082P06LogP2_exact : (q11EdgeS000G032082P06LogY ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P06LogP2 := by
  have hBridge1 : q11EdgeS000G032082P06LogP2 = N3.frac (26682905885742598118837641084187123014881) (22845111892126057570371396753827293615523212451041) := rfl
  have hBridge2 : q11EdgeS000G032082P06LogP1 = N3.frac (163349030868697222641) (4779656043286593815186929) := rfl
  have hBridge3 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt4 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge8 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge10 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge9.trans hBridge8
  have hInt11 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (22845111892126057570371396753827293615523212451041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (163349030868697222641 : Int) * (163349030868697222641 : Int) * (22845111892126057570371396753827293615523212451041 : Int) = (26682905885742598118837641084187123014881 : Int) * 4779656043286593815186929 * 4779656043286593815186929 := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogP1 * (q11EdgeS000G032082P06LogY ^ 2)) = N3.frac (26682905885742598118837641084187123014881) (22845111892126057570371396753827293615523212451041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (22845111892126057570371396753827293615523212451041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (22845111892126057570371396753827293615523212451041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (26682905885742598118837641084187123014881 : Int) * 22845111892126057570371396753827293615523212451041 = (26682905885742598118837641084187123014881 : Int) * 22845111892126057570371396753827293615523212451041 := rfl
  have hBridge19 : (q11EdgeS000G032082P06LogP1 * (q11EdgeS000G032082P06LogY ^ 2)) = q11EdgeS000G032082P06LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 1 q11EdgeS000G032082P06LogP1 q11EdgeS000G032082P06LogP2 q11EdgeS000G032082P06LogP1_exact hBridge19
theorem q11EdgeS000G032082P06LogP3_exact : (q11EdgeS000G032082P06LogY ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P06LogP3 := by
  have hBridge1 : q11EdgeS000G032082P06LogP3 = N3.frac (4358626817196710467327740464247804956012836741593335213120721) (109191777114758742959528233469666808685900775750585080136418479491675643089) := rfl
  have hBridge2 : q11EdgeS000G032082P06LogP2 = N3.frac (26682905885742598118837641084187123014881) (22845111892126057570371396753827293615523212451041) := rfl
  have hBridge3 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt4 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge8 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge10 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge9.trans hBridge8
  have hInt11 : (22845111892126057570371396753827293615523212451041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (109191777114758742959528233469666808685900775750585080136418479491675643089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (26682905885742598118837641084187123014881 : Int) * (163349030868697222641 : Int) * (109191777114758742959528233469666808685900775750585080136418479491675643089 : Int) = (4358626817196710467327740464247804956012836741593335213120721 : Int) * 22845111892126057570371396753827293615523212451041 * 4779656043286593815186929 := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogP2 * (q11EdgeS000G032082P06LogY ^ 2)) = N3.frac (4358626817196710467327740464247804956012836741593335213120721) (109191777114758742959528233469666808685900775750585080136418479491675643089) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (109191777114758742959528233469666808685900775750585080136418479491675643089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (109191777114758742959528233469666808685900775750585080136418479491675643089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (4358626817196710467327740464247804956012836741593335213120721 : Int) * 109191777114758742959528233469666808685900775750585080136418479491675643089 = (4358626817196710467327740464247804956012836741593335213120721 : Int) * 109191777114758742959528233469666808685900775750585080136418479491675643089 := rfl
  have hBridge19 : (q11EdgeS000G032082P06LogP2 * (q11EdgeS000G032082P06LogY ^ 2)) = q11EdgeS000G032082P06LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 2 q11EdgeS000G032082P06LogP2 q11EdgeS000G032082P06LogP3 q11EdgeS000G032082P06LogP2_exact hBridge19
theorem q11EdgeS000G032082P06LogP4_exact : (q11EdgeS000G032082P06LogY ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P06LogP4 := by
  have hBridge1 : q11EdgeS000G032082P06LogP4 = N3.frac (711977466507396984656197097255649933580029671756658412094003552964706154947444161) (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681) := rfl
  have hBridge2 : q11EdgeS000G032082P06LogP3 = N3.frac (4358626817196710467327740464247804956012836741593335213120721) (109191777114758742959528233469666808685900775750585080136418479491675643089) := rfl
  have hBridge3 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt4 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge8 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge10 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge9.trans hBridge8
  have hInt11 : (109191777114758742959528233469666808685900775750585080136418479491675643089 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (4358626817196710467327740464247804956012836741593335213120721 : Int) * (163349030868697222641 : Int) * (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 : Int) = (711977466507396984656197097255649933580029671756658412094003552964706154947444161 : Int) * 109191777114758742959528233469666808685900775750585080136418479491675643089 * 4779656043286593815186929 := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogP3 * (q11EdgeS000G032082P06LogY ^ 2)) = N3.frac (711977466507396984656197097255649933580029671756658412094003552964706154947444161) (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (711977466507396984656197097255649933580029671756658412094003552964706154947444161 : Int) * 521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 = (711977466507396984656197097255649933580029671756658412094003552964706154947444161 : Int) * 521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 := rfl
  have hBridge19 : (q11EdgeS000G032082P06LogP3 * (q11EdgeS000G032082P06LogY ^ 2)) = q11EdgeS000G032082P06LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 3 q11EdgeS000G032082P06LogP3 q11EdgeS000G032082P06LogP4 q11EdgeS000G032082P06LogP3_exact hBridge19
theorem q11EdgeS000G032082P06LogP5_exact : (q11EdgeS000G032082P06LogY ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P06LogP5 := by
  have hBridge1 : q11EdgeS000G032082P06LogP5 = N3.frac (116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201) (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649) := rfl
  have hBridge2 : q11EdgeS000G032082P06LogP4 = N3.frac (711977466507396984656197097255649933580029671756658412094003552964706154947444161) (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681) := rfl
  have hBridge3 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt4 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge8 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge10 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge9.trans hBridge8
  have hInt11 : (521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (711977466507396984656197097255649933580029671756658412094003552964706154947444161 : Int) * (163349030868697222641 : Int) * (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 : Int) = (116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201 : Int) * 521899137363759418263952336186068143425054682349090625974338262587917066605089190075354330821983681 * 4779656043286593815186929 := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogP4 * (q11EdgeS000G032082P06LogY ^ 2)) = N3.frac (116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201) (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201 : Int) * 2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 = (116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201 : Int) * 2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 := rfl
  have hBridge19 : (q11EdgeS000G032082P06LogP4 * (q11EdgeS000G032082P06LogY ^ 2)) = q11EdgeS000G032082P06LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 4 q11EdgeS000G032082P06LogP4 q11EdgeS000G032082P06LogP5 q11EdgeS000G032082P06LogP4_exact hBridge19
theorem q11EdgeS000G032082P06LogP6_exact : (q11EdgeS000G032082P06LogY ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P06LogP6 := by
  have hBridge1 : q11EdgeS000G032082P06LogP6 = N3.frac (18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841) (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921) := rfl
  have hBridge2 : q11EdgeS000G032082P06LogP5 = N3.frac (116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201) (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649) := rfl
  have hBridge3 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hInt4 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge8 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge10 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge9.trans hBridge8
  have hInt11 : (2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (116300829154333633006466038378782589304931534698996445614275791378348506116521082978036773982132449201 : Int) * (163349030868697222641 : Int) * (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 : Int) = (18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841 : Int) * 2494498365886752857623311290986425135433743495420355565973239730700015482580148044006901311421894110497674581711755602505649 * 4779656043286593815186929 := rfl
  have hBridge15 : (q11EdgeS000G032082P06LogP5 * (q11EdgeS000G032082P06LogY ^ 2)) = N3.frac (18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841) (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841 : Int) * 11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 = (18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841 : Int) * 11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 := rfl
  have hBridge19 : (q11EdgeS000G032082P06LogP5 * (q11EdgeS000G032082P06LogY ^ 2)) = q11EdgeS000G032082P06LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06LogY ^ 2) 5 q11EdgeS000G032082P06LogP5 q11EdgeS000G032082P06LogP6 q11EdgeS000G032082P06LogP5_exact hBridge19
def q11EdgeS000G032082P06LogPositive : QI := ⟨((93658464301 : Rat) / 137438953472), ((374633857205 : Rat) / 549755813888)⟩
theorem q11EdgeS000G032082P06LogPositive_exact : logPos q11EdgeS000G032082P06LogArgument q11EdgeS000G032082P06LogK = q11EdgeS000G032082P06LogPositive := by
  refine q11LogPos082_exact q11EdgeS000G032082P06LogArgument q11EdgeS000G032082P06LogK q11EdgeS000G032082P06LogDown q11EdgeS000G032082P06LogUp q11EdgeS000G032082P06LogY q11EdgeS000G032082P06LogH0 q11EdgeS000G032082P06LogP6 q11EdgeS000G032082P06LogPositive
    q11EdgeS000G032082P06LogDown_exact q11EdgeS000G032082P06LogUp_exact q11EdgeS000G032082P06LogY_exact q11EdgeS000G032082P06LogH0_exact q11EdgeS000G032082P06LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P06LogDown = N3.frac (1086730820647) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082P06LogUp = N3.frac (135841352581) (137438953472) := rfl
  have hBridge6 : q11EdgeS000G032082P06LogY = N3.frac (-12780807129) (2186242448423) := rfl
  have hBridge7 : q11EdgeS000G032082P06LogH0 = N3.frac (960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228) (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865) := rfl
  have hBridge8 : q11EdgeS000G032082P06LogP6 = N3.frac (18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841) (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921) := rfl
  have hInt9 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt10 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt11 : (0 : Int) * 1099511627776 < (1086730820647 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1086730820646 rfl
  have hBridge12 : (0 : Rat) < q11EdgeS000G032082P06LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2186242448423 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2186242448422 rfl
  have hInt14 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt15 : (-12780807129 : Int) * 1 < (0 : Int) * 2186242448423 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 12780807128 rfl
  have hBridge16 : q11EdgeS000G032082P06LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS000G032082P06LogY) = N3.frac (12780807129) (2186242448423) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-12780807129) (2186242448423))
  have hInt18 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (-12780807129 : Int) * (960392811727930757435549880902478453942039378235134631591419520239492255780005614921185846063486697795661948231361102186577228 : Int) * (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 : Int) = (-12274595294772692233050645675873497577911315038146336137718403219506662410013387218844720834502107373783464813229408916199503723731458412 : Int) * 2186242448423 * 960381870866399850184974847029773677141991245736836892899697296319505960793356996942657004897429232541604713959025906964674865 := rfl
  have hBridge22 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0) = N3.frac (-12274595294772692233050645675873497577911315038146336137718403219506662410013387218844720834502107373783464813229408916199503723731458412) (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (2 : Int) * (-12274595294772692233050645675873497577911315038146336137718403219506662410013387218844720834502107373783464813229408916199503723731458412 : Int) * (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 : Int) = (-24549190589545384466101291351746995155822630076292672275436806439013324820026774437689441669004214747566929626458817832399007447462916824 : Int) * 1 * 2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 := rfl
  have hBridge27 : ((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) = N3.frac (-24549190589545384466101291351746995155822630076292672275436806439013324820026774437689441669004214747566929626458817832399007447462916824) (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (26066228072972838354379479398969986805444232006362884458122095386416214284888415251362898829144400678004293185845587156610137248558822374925768903003986617000583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (12780807129 : Int) * (18997627731586326525197278838929322877987490081452986202215636909187776627056466363805083842452619669549533409511719559841 : Int) * (26066228072972838354379479398969986805444232006362884458122095386416214284888415251362898829144400678004293185845587156610137248558822374925768903003986617000583 : Int) = (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489 : Int) * 2186242448423 * 11922844189479151153243822874098659770282028173086494998338129423292208229430467617703949652182231334633389814822433300837752264841421268981713461921 := rfl
  have hBridge32 : ((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) = N3.frac (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489) (26066228072972838354379479398969986805444232006362884458122095386416214284888415251362898829144400678004293185845587156610137248558822374925768903003986617000583) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (2186242448423 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt35 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (-12780807129 : Int) * (-12780807129 : Int) * (4779656043286593815186929 : Int) = (163349030868697222641 : Int) * 2186242448423 * 2186242448423 := rfl
  have hBridge37 : (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) = N3.frac (163349030868697222641) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS000G032082P06LogY ^ 2) = (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogY) := pow_two q11EdgeS000G032082P06LogY
  have hBridge39 : (q11EdgeS000G032082P06LogY ^ 2) = N3.frac (163349030868697222641) (4779656043286593815186929) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt43 : ((1 : Int) * 4779656043286593815186929 - (163349030868697222641 : Int) * 1) * (4779656043286593815186929 : Int) = (4779492694255725117964288 : Int) * 1 * 4779656043286593815186929 := rfl
  have hBridge44 : ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2)) = N3.frac (4779492694255725117964288) (4779656043286593815186929) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (26066228072972838354379479398969986805444232006362884458122095386416214284888415251362898829144400678004293185845587156610137248558822374925768903003986617000583 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (4779656043286593815186929 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt47 : (26065337236256647637891964282300294334559084080215421249024739958508591128832790064055333118523600482973327302111647898795235200665203849584549361423177299787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt48 : (4779492694255725117964288 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489 : Int) * 4779656043286593815186929 * (26065337236256647637891964282300294334559084080215421249024739958508591128832790064055333118523600482973327302111647898795235200665203849584549361423177299787776 : Int) = (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489 : Int) * 26066228072972838354379479398969986805444232006362884458122095386416214284888415251362898829144400678004293185845587156610137248558822374925768903003986617000583 * (4779492694255725117964288 : Int) := rfl
  have hBridge50 : (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))) = N3.frac (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489) (26065337236256647637891964282300294334559084080215421249024739958508591128832790064055333118523600482973327302111647898795235200665203849584549361423177299787776) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt52 : (26065337236256647637891964282300294334559084080215421249024739958508591128832790064055333118523600482973327302111647898795235200665203849584549361423177299787776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt53 : (13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (2 : Int) * (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489 : Int) * (13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 : Int) = (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489 : Int) * 1 * 26065337236256647637891964282300294334559084080215421249024739958508591128832790064055333118523600482973327302111647898795235200665203849584549361423177299787776 := rfl
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2)))) = N3.frac (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489) (13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := rfl
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS000G032082P06LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS000G032082P06LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS000G032082P06LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt64 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1 rfl
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS000G032082P06LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt68 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : ((135841352581 : Int) * 1099511627776 - (1086730820647 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := rfl
  have hBridge71 : (q11EdgeS000G032082P06LogUp - q11EdgeS000G032082P06LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt73 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (1086730820647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (1086730820647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : (1 : Int) * 1099511627776 * (1086730820647 : Int) = (1 : Int) * 1099511627776 * (1086730820647 : Int) := rfl
  have hBridge77 : ((q11EdgeS000G032082P06LogUp - q11EdgeS000G032082P06LogDown) / q11EdgeS000G032082P06LogDown) = N3.frac (1) (1086730820647) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt79 : (13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt80 : (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt81 : ((-24549190589545384466101291351746995155822630076292672275436806439013324820026774437689441669004214747566929626458817832399007447462916824 : Int) * 13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 - (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489 : Int) * 2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895) * (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) = (-58666338536311781248295747590607642361455510172442859872911725482379836737165818127145393653730489824498325363210200257116914166917777263476950631132763812188921 : Int) * 2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 * 13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 := rfl
  have hBridge82 : (((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) = N3.frac (-58666338536311781248295747590607642361455510172442859872911725482379836737165818127145393653730489824498325363210200257116914166917777263476950631132763812188921) (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge87 : ((q11EdgeS000G032082P06LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt90 : (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt91 : ((-58666338536311781248295747590607642361455510172442859872911725482379836737165818127145393653730489824498325363210200257116914166917777263476950631132763812188921 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880) * (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 : Int) = (326085405538307457340163288634885843636538942496292915398920794604688426582951512585855528061137671657415424022009285200326204418722521024571721630015887762953913075851906218071 : Int) * 5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 * 1000000000000000000000 := rfl
  have hBridge92 : ((((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) + ((q11EdgeS000G032082P06LogK : Rat) * L2.lo)) = N3.frac (326085405538307457340163288634885843636538942496292915398920794604688426582951512585855528061137671657415424022009285200326204418722521024571721630015887762953913075851906218071) (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt95 : (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt96 : ((-24549190589545384466101291351746995155822630076292672275436806439013324820026774437689441669004214747566929626458817832399007447462916824 : Int) * 13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 + (242805015945946620532163179515988732566125310405851116731616247804222661114742859588068723140061154317304300818911061759464594906489 : Int) * 2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895) * (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) = (-58666338536311781248295747403647780083076612362677211645600401406463347724660458243800882844479040766146323480397283439269825342593465632915433076345025734192391 : Int) * 2099627612784019420791719799017042293094462850105334149456430041261110058218611844549432975718047587330131717059219364542538985027726987895 * 13032668618128323818945982141150147167279542040107710624512369979254295564416395032027666559261800241486663651055823949397617600332601924792274680711588649893888 := rfl
  have hBridge97 : (((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) = N3.frac (-58666338536311781248295747403647780083076612362677211645600401406463347724660458243800882844479040766146323480397283439269825342593465632915433076345025734192391) (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (1086730820647 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt100 : (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt101 : ((-58666338536311781248295747403647780083076612362677211645600401406463347724660458243800882844479040766146323480397283439269825342593465632915433076345025734192391 : Int) * 1086730820647 + (1 : Int) * 5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880) * (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) = (-58666338531694651299784558962698379013317180889786554580697048919004868004146718315887618772359718917287199510065318163037289040001410878867883090437511938649351 : Int) * 5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 * 1086730820647 := rfl
  have hBridge102 : ((((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) + ((q11EdgeS000G032082P06LogUp - q11EdgeS000G032082P06LogDown) / q11EdgeS000G032082P06LogDown)) = N3.frac (-58666338531694651299784558962698379013317180889786554580697048919004868004146718315887618772359718917287199510065318163037289040001410878867883090437511938649351) (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := rfl
  have hBridge107 : ((q11EdgeS000G032082P06LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt110 : (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt111 : ((-58666338531694651299784558962698379013317180889786554580697048919004868004146718315887618772359718917287199510065318163037289040001410878867883090437511938649351 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880) * (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 : Int) = (326085405538747781165382325313761639765616141708081008198261738918578543972960092054894556102373698706913197905682063824579667270492240969060928927991742981324788982993969514409 : Int) * 5017577417979404670294203124342806659402623685441468590437262442012903792300312087330651625315793092972365505656492220518082776128051741045025752073961630209146880 * 500000000000000000000 := rfl
  have hBridge112 : (((((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) + ((q11EdgeS000G032082P06LogUp - q11EdgeS000G032082P06LogDown) / q11EdgeS000G032082P06LogDown)) + ((q11EdgeS000G032082P06LogK : Rat) * L2.hi)) = N3.frac (326085405538747781165382325313761639765616141708081008198261738918578543972960092054894556102373698706913197905682063824579667270492240969060928927991742981324788982993969514409) (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt114 : (749267714408 : Int) * 478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 ≤ (326085405538307457340163288634885843636538942496292915398920794604688426582951512585855528061137671657415424022009285200326204418722521024571721630015887762953913075851906218071 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 92547709375946228831340304754631147873469623944150818085172812249457456291503334186504111658446911234111857621632315085257404998109108933611093692051208194740363743741236740096 rfl
  have hInt115 : (326085405538307457340163288634885843636538942496292915398920794604688426582951512585855528061137671657415424022009285200326204418722521024571721630015887762953913075851906218071 : Int) * 1099511627776 < ((749267714408 : Int)+1) * 478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 385965762034748338877075978313339763095561107775959940737960889266970899144851502022855212350093537238136744831264968518227967175968091101963414219055056893259636256258763259903 rfl
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) + ((q11EdgeS000G032082P06LogK : Rat) * L2.lo))) = N3.frac (749267714408) 1099511627776 := root129_rdn_cert (749267714408 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt118 : ((749267714410 : Int)-1) * 478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 < (326085405538747781165382325313761639765616141708081008198261738918578543972960092054894556102373698706913197905682063824579667270492240969060928927991742981324788982993969514409 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 98175403780389599656299617296251347024588973601946281832333569021086951463704014069477739858370348887301349662557844435843811297012585959367826877610650639411002779559876624383 rfl
  have hInt119 : (326085405538747781165382325313761639765616141708081008198261738918578543972960092054894556102373698706913197905682063824579667270492240969060928927991742981324788982993969514409 : Int) * 1099511627776 ≤ (749267714410 : Int) * 478513471410694567708416283067970910969030731720110758823133701516428355436354836209359324008540448472248602452897283603485372174077200035574507911106265088000000000000000000000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 380338067630304968052116665771719563944441758118164476990800132495341403972650822139881584150170099584947252790339439167641560877064614076206681033495614448588997220440123375616 rfl
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) + ((q11EdgeS000G032082P06LogUp - q11EdgeS000G032082P06LogDown) / q11EdgeS000G032082P06LogDown)) + ((q11EdgeS000G032082P06LogK : Rat) * L2.hi))) = N3.frac (749267714410) 1099511627776 := root129_rup_cert (749267714410 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS000G032082P06LogPositive.lo = N3.frac (93658464301) (137438953472) := rfl
  have hBridge122 : q11EdgeS000G032082P06LogPositive.hi = N3.frac (374633857205) (549755813888) := rfl
  have hInt123 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt124 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt125 : (749267714408 : Int) * 137438953472 = (93658464301 : Int) * 1099511627776 := rfl
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) - ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) + ((q11EdgeS000G032082P06LogK : Rat) * L2.lo))) = q11EdgeS000G032082P06LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt128 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt129 : (749267714410 : Int) * 549755813888 = (374633857205 : Int) * 1099511627776 := rfl
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS000G032082P06LogY * q11EdgeS000G032082P06LogH0)) + ((2 : Rat) * (((-q11EdgeS000G032082P06LogY) * q11EdgeS000G032082P06LogP6) / ((1 : Rat) - (q11EdgeS000G032082P06LogY ^ 2))))) + ((q11EdgeS000G032082P06LogUp - q11EdgeS000G032082P06LogDown) / q11EdgeS000G032082P06LogDown)) + ((q11EdgeS000G032082P06LogK : Rat) * L2.hi))) = q11EdgeS000G032082P06LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS000G032082P06LogValue : QI := ⟨((93658464301 : Rat) / 137438953472), ((374633857205 : Rat) / 549755813888)⟩
theorem q11EdgeS000G032082P06LogValue_exact : logI q11EdgeS000G032082P06LogArgument = q11EdgeS000G032082P06LogValue := by
  refine q11LogI082_exact q11EdgeS000G032082P06LogArgument q11EdgeS000G032082P06LogK q11EdgeS000G032082P06LogPositive q11EdgeS000G032082P06LogValue q11EdgeS000G032082P06LogK_exact q11EdgeS000G032082P06LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P06LogArgument = N3.frac (11250507422341789099050204701829) (5691411108538396866567844140625) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (5691411108538396866567844140625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 5691411108538396866567844140624 rfl
  have hInt7 : (0 : Int) * 5691411108538396866567844140625 < (11250507422341789099050204701829 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 11250507422341789099050204701828 rfl
  have hBridge8 : (0 : Rat) < q11EdgeS000G032082P06LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P06LogPositive.lo = N3.frac (93658464301) (137438953472) := rfl
  have hBridge10 : q11EdgeS000G032082P06LogPositive.hi = N3.frac (374633857205) (549755813888) := rfl
  have hBridge11 : q11EdgeS000G032082P06LogValue.lo = N3.frac (93658464301) (137438953472) := rfl
  have hBridge12 : q11EdgeS000G032082P06LogValue.hi = N3.frac (374633857205) (549755813888) := rfl
  have hInt13 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (93658464301 : Int) * 137438953472 = (93658464301 : Int) * 137438953472 := rfl
  have hBridge16 : q11EdgeS000G032082P06LogPositive.lo = q11EdgeS000G032082P06LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (374633857205 : Int) * 549755813888 = (374633857205 : Int) * 549755813888 := rfl
  have hBridge20 : q11EdgeS000G032082P06LogPositive.hi = q11EdgeS000G032082P06LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS000G032082P06AtanMagnitude : Rat := ((1117138075965941 : Rat) / 45375097656250)
def q11EdgeS000G032082P06AtanReduced : Rat := ((45375097656250 : Rat) / 1117138075965941)
def q11EdgeS000G032082P06AtanRatio : Rat := ((45375097656250 : Rat) / 1117138075965941)
def q11EdgeS000G032082P06AtanDown : Rat := ((44659159469 : Rat) / 1099511627776)
def q11EdgeS000G032082P06AtanUp : Rat := ((22329579735 : Rat) / 549755813888)
def q11EdgeS000G032082P06AtanIndex : Nat := 0
theorem q11EdgeS000G032082P06AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS000G032082P06AtanArgument = q11EdgeS000G032082P06AtanMagnitude := by
  have hBridge1 : q11EdgeS000G032082P06AtanArgument = N3.frac (1117138075965941) (45375097656250) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (45375097656250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45375097656249 rfl
  have hInt5 : (0 : Int) * 45375097656250 ≤ (1117138075965941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1117138075965941 rfl
  have hBridge6 : (0 : Rat) ≤ q11EdgeS000G032082P06AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS000G032082P06AtanMagnitude = N3.frac (1117138075965941) (45375097656250) := rfl
  have hInt8 : (45375097656250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (45375097656250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1117138075965941 : Int) * 45375097656250 = (1117138075965941 : Int) * 45375097656250 := rfl
  have hBridge11 : q11EdgeS000G032082P06AtanArgument = q11EdgeS000G032082P06AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS000G032082P06AtanReduced_exact : q11AtanPArg082 q11EdgeS000G032082P06AtanMagnitude = q11EdgeS000G032082P06AtanReduced := by
  have hBridge1 : q11EdgeS000G032082P06AtanMagnitude = N3.frac (1117138075965941) (45375097656250) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt4 : 0 < (45375097656250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45375097656249 rfl
  have hInt5 : (1 : Int) * 45375097656250 < (1117138075965941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071762978309690 rfl
  have hBridge6 : (1 : Rat) < q11EdgeS000G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (45375097656250 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt11 : (1 : Int) * 45375097656250 * (1117138075965941 : Int) = (45375097656250 : Int) * 1 * (1117138075965941 : Int) := rfl
  have hBridge12 : ((1 : Rat) / q11EdgeS000G032082P06AtanMagnitude) = N3.frac (45375097656250) (1117138075965941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS000G032082P06AtanReduced = N3.frac (45375097656250) (1117138075965941) := rfl
  have hInt14 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (45375097656250 : Int) * 1117138075965941 = (45375097656250 : Int) * 1117138075965941 := rfl
  have hBridge17 : ((1 : Rat) / q11EdgeS000G032082P06AtanMagnitude) = q11EdgeS000G032082P06AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS000G032082P06AtanIndex_exact : atIdx q11EdgeS000G032082P06AtanReduced = q11EdgeS000G032082P06AtanIndex := by
  have hBridge1 : q11EdgeS000G032082P06AtanReduced = N3.frac (45375097656250) (1117138075965941) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (8 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := rfl
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (1117138075965941 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1117138075965940 rfl
  have hInt11 : 0 < (8 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 7 rfl
  have hInt12 : (45375097656250 : Int) * 8 < (1 : Int) * 1117138075965941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 754137294715940 rfl
  have hBridge13 : q11EdgeS000G032082P06AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS000G032082P06AtanIndex]
theorem q11EdgeS000G032082P06AtanRatio_exact : (q11EdgeS000G032082P06AtanReduced - (q11EdgeS000G032082P06AtanIndex : Rat) / 4) / (1 + q11EdgeS000G032082P06AtanReduced * ((q11EdgeS000G032082P06AtanIndex : Rat) / 4)) = q11EdgeS000G032082P06AtanRatio := by
  have hBridge1 : q11EdgeS000G032082P06AtanReduced = N3.frac (45375097656250) (1117138075965941) := rfl
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS000G032082P06AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS000G032082P06AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS000G032082P06AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (4 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := rfl
  have hBridge11 : ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : ((45375097656250 : Int) * 1 - (0 : Int) * 1117138075965941) * (1117138075965941 : Int) = (45375097656250 : Int) * 1117138075965941 * 1 := rfl
  have hBridge16 : (q11EdgeS000G032082P06AtanReduced - ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (45375097656250) (1117138075965941) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt19 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt20 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt21 : (45375097656250 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1117138075965941 * 1 := rfl
  have hBridge22 : (q11EdgeS000G032082P06AtanReduced * ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := rfl
  have hBridge27 : ((1 : Rat) + (q11EdgeS000G032082P06AtanReduced * ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt30 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (45375097656250 : Int) * 1 * (1117138075965941 : Int) = (45375097656250 : Int) * 1117138075965941 * (1 : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P06AtanReduced - ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P06AtanReduced * ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat))))) = N3.frac (45375097656250) (1117138075965941) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS000G032082P06AtanRatio = N3.frac (45375097656250) (1117138075965941) := rfl
  have hInt35 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (1117138075965941 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (45375097656250 : Int) * 1117138075965941 = (45375097656250 : Int) * 1117138075965941 := rfl
  have hBridge38 : ((q11EdgeS000G032082P06AtanReduced - ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS000G032082P06AtanReduced * ((q11EdgeS000G032082P06AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS000G032082P06AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS000G032082P06AtanDown_exact : rdn q11EdgeS000G032082P06AtanRatio = q11EdgeS000G032082P06AtanDown := by
  have hBridge1 : q11EdgeS000G032082P06AtanRatio = N3.frac (45375097656250) (1117138075965941) := rfl
  have hInt2 : 0 < (1117138075965941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : (44659159469 : Int) * 1117138075965941 ≤ (45375097656250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1063604668354671 rfl
  have hInt4 : (45375097656250 : Int) * 1099511627776 < ((44659159469 : Int)+1) * 1117138075965941 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 53533407611269 rfl
  have hBridge5 : (rdn q11EdgeS000G032082P06AtanRatio) = N3.frac (44659159469) 1099511627776 := root129_rdn_cert (44659159469 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44659159469 : Int) * 1099511627776 = (44659159469 : Int) * 1099511627776 := rfl
  have hBridge10 : (rdn q11EdgeS000G032082P06AtanRatio) = q11EdgeS000G032082P06AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS000G032082P06AtanUp_exact : rup q11EdgeS000G032082P06AtanRatio = q11EdgeS000G032082P06AtanUp := by
  have hBridge1 : q11EdgeS000G032082P06AtanRatio = N3.frac (45375097656250) (1117138075965941) := rfl
  have hInt2 : 0 < (1117138075965941 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt3 : ((44659159470 : Int)-1) * 1117138075965941 < (45375097656250 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1063604668354670 rfl
  have hInt4 : (45375097656250 : Int) * 1099511627776 ≤ (44659159470 : Int) * 1117138075965941 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 53533407611270 rfl
  have hBridge5 : (rup q11EdgeS000G032082P06AtanRatio) = N3.frac (44659159470) 1099511627776 := root129_rup_cert (44659159470 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS000G032082P06AtanUp = N3.frac (22329579735) (549755813888) := rfl
  have hInt7 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt8 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt9 : (44659159470 : Int) * 549755813888 = (22329579735 : Int) * 1099511627776 := rfl
  have hBridge10 : (rup q11EdgeS000G032082P06AtanRatio) = q11EdgeS000G032082P06AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS000G032082P06AtanH0 : Rat := ((8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS000G032082P06AtanH1 : Rat := ((2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS000G032082P06AtanH2 : Rat := ((1222984000146613487442628180589391094959547481395724696260656284584162724893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS000G032082P06AtanH3 : Rat := ((144503255636997792275996825771525015247998455804975 : Rat) / (693 * 2 ^ 160))
def q11EdgeS000G032082P06AtanH4 : Rat := ((13280234051040622770510287 : Rat) / (99 * 2 ^ 80))
def q11EdgeS000G032082P06AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS000G032082P06AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS000G032082P06AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS000G032082P06AtanP1 : Rat := ((1994440524477572361961 : Rat) / (1 * 2 ^ 80))
def q11EdgeS000G032082P06AtanP2 : Rat := ((3977793005678373919902904376037008399765521 : Rat) / (1 * 2 ^ 160))
def q11EdgeS000G032082P06AtanP3 : Rat := ((7933471568508395057392849150890916346868664210597420782539746681 : Rat) / (1 * 2 ^ 240))
def q11EdgeS000G032082P06AtanP4 : Rat := ((15822837196023792092188597787572235389351252614597699791889060191292996614807780401441 : Rat) / (1 * 2 ^ 320))
def q11EdgeS000G032082P06AtanP5 : Rat := ((31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801 : Rat) / (1 * 2 ^ 400))
def q11EdgeS000G032082P06AtanP6 : Rat := ((62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS000G032082P06AtanH6_exact : hsum (-q11EdgeS000G032082P06AtanDown ^ 2) 6 0 = q11EdgeS000G032082P06AtanH6 := by
  have hBridge1 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge8 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (-1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := rfl
  have hBridge15 : (0 : Rat) = q11EdgeS000G032082P06AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS000G032082P06AtanH5_exact : hsum (-q11EdgeS000G032082P06AtanDown ^ 2) 5 1 = q11EdgeS000G032082P06AtanH5 := by
  have hBridge1 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge8 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (-1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P06AtanH6 = N3.frac (0) (1) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (-1994440524477572361961 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := rfl
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := rfl
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH6)) = q11EdgeS000G032082P06AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P06AtanDown ^ 2) 5 0 q11EdgeS000G032082P06AtanH6 q11EdgeS000G032082P06AtanH5 q11EdgeS000G032082P06AtanH6_exact hBridge33
private theorem root158SharedFracBridge_dbdc51af7c856f83 : q11EdgeS000G032082P06AtanH4 = N3.frac (13280234051040622770510287) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanH4_exact : hsum (-q11EdgeS000G032082P06AtanDown ^ 2) 4 2 = q11EdgeS000G032082P06AtanH4 := by
  have hBridge1 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge8 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (-1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P06AtanH4 = N3.frac (13280234051040622770510287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbdc51af7c856f83
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P06AtanH5 = N3.frac (1) (11) := rfl
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1994440524477572361961 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1994440524477572361961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH5) = N3.frac (-1994440524477572361961) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1994440524477572361961 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13280234051040622770510287 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH5)) = N3.frac (13280234051040622770510287) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13280234051040622770510287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13280234051040622770510287 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH5)) = q11EdgeS000G032082P06AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P06AtanDown ^ 2) 4 1 q11EdgeS000G032082P06AtanH5 q11EdgeS000G032082P06AtanH4 q11EdgeS000G032082P06AtanH5_exact hBridge33
private theorem root158SharedFracBridge_59a175673c89812e : q11EdgeS000G032082P06AtanH3 = N3.frac (144503255636997792275996825771525015247998455804975) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanH3_exact : hsum (-q11EdgeS000G032082P06AtanDown ^ 2) 3 3 = q11EdgeS000G032082P06AtanH3 := by
  have hBridge1 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge8 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (-1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P06AtanH3 = N3.frac (144503255636997792275996825771525015247998455804975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59a175673c89812e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P06AtanH4 = N3.frac (13280234051040622770510287) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_dbdc51af7c856f83
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-1994440524477572361961 : Int) * (13280234051040622770510287 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-26486636965942375166853238198143385419837992807 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH4) = N3.frac (-26486636965942375166853238198143385419837992807) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-26486636965942375166853238198143385419837992807 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144503255636997792275996825771525015247998455804975 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH4)) = N3.frac (144503255636997792275996825771525015247998455804975) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144503255636997792275996825771525015247998455804975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144503255636997792275996825771525015247998455804975 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH4)) = q11EdgeS000G032082P06AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P06AtanDown ^ 2) 3 2 q11EdgeS000G032082P06AtanH4 q11EdgeS000G032082P06AtanH3 q11EdgeS000G032082P06AtanH4_exact hBridge33
private theorem root158SharedFracBridge_3553ad4d394015bc : q11EdgeS000G032082P06AtanH2 = N3.frac (1222984000146613487442628180589391094959547481395724696260656284584162724893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanH2_exact : hsum (-q11EdgeS000G032082P06AtanDown ^ 2) 2 4 = q11EdgeS000G032082P06AtanH2 := by
  have hBridge1 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge8 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (-1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P06AtanH2 = N3.frac (1222984000146613487442628180589391094959547481395724696260656284584162724893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3553ad4d394015bc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P06AtanH3 = N3.frac (144503255636997792275996825771525015247998455804975) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_59a175673c89812e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-1994440524477572361961 : Int) * (144503255636997792275996825771525015247998455804975 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-288203148961370591719397485090287301779771827815848343523362582324555975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH3) = N3.frac (-288203148961370591719397485090287301779771827815848343523362582324555975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-288203148961370591719397485090287301779771827815848343523362582324555975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222984000146613487442628180589391094959547481395724696260656284584162724893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH3)) = N3.frac (1222984000146613487442628180589391094959547481395724696260656284584162724893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222984000146613487442628180589391094959547481395724696260656284584162724893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222984000146613487442628180589391094959547481395724696260656284584162724893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH3)) = q11EdgeS000G032082P06AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P06AtanDown ^ 2) 2 3 q11EdgeS000G032082P06AtanH3 q11EdgeS000G032082P06AtanH2 q11EdgeS000G032082P06AtanH3_exact hBridge33
private theorem root158SharedFracBridge_909c7c49c62be911 : q11EdgeS000G032082P06AtanH1 = N3.frac (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanH1_exact : hsum (-q11EdgeS000G032082P06AtanDown ^ 2) 1 5 = q11EdgeS000G032082P06AtanH1 := by
  have hBridge1 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge8 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (-1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P06AtanH1 = N3.frac (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_909c7c49c62be911
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P06AtanH2 = N3.frac (1222984000146613487442628180589391094959547481395724696260656284584162724893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_3553ad4d394015bc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1994440524477572361961 : Int) * (1222984000146613487442628180589391094959547481395724696260656284584162724893 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-2439168850680091238311072941925187157953629195916380547007729108930431553481699949152723860995173 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH2) = N3.frac (-2439168850680091238311072941925187157953629195916380547007729108930431553481699949152723860995173) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-2439168850680091238311072941925187157953629195916380547007729108930431553481699949152723860995173 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH2)) = N3.frac (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH2)) = q11EdgeS000G032082P06AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P06AtanDown ^ 2) 1 4 q11EdgeS000G032082P06AtanH2 q11EdgeS000G032082P06AtanH1 q11EdgeS000G032082P06AtanH2_exact hBridge33
private theorem root158SharedFracBridge_24c44d054d4a4b61 : q11EdgeS000G032082P06AtanH0 = N3.frac (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanH0_exact : hsum (-q11EdgeS000G032082P06AtanDown ^ 2) 0 6 = q11EdgeS000G032082P06AtanH0 := by
  have hBridge1 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt2 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt3 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge8 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (-1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS000G032082P06AtanH0 = N3.frac (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24c44d054d4a4b61
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt14 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt15 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt16 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := rfl
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS000G032082P06AtanH1 = N3.frac (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_909c7c49c62be911
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-1994440524477572361961 : Int) * (2464625857637971053927938997683907505208170094126017568741825327925733351723158135327368486550750107 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-4915549688148461583275192081444841604867542107351944502681058030031287663962997663932681515927968840086775658496263479827 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH1) = N3.frac (-4915549688148461583275192081444841604867542107351944502681058030031287663962997663932681515927968840086775658496263479827) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-4915549688148461583275192081444841604867542107351944502681058030031287663962997663932681515927968840086775658496263479827 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH1)) = N3.frac (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS000G032082P06AtanDown ^ 2)) * q11EdgeS000G032082P06AtanH1)) = q11EdgeS000G032082P06AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS000G032082P06AtanDown ^ 2) 0 5 q11EdgeS000G032082P06AtanH1 q11EdgeS000G032082P06AtanH0 q11EdgeS000G032082P06AtanH1_exact hBridge33
theorem q11EdgeS000G032082P06AtanP0_exact : (q11EdgeS000G032082P06AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS000G032082P06AtanP0 := by
  have hBridge1 : q11EdgeS000G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt4 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := rfl
  have hBridge6 : (1 : Rat) = q11EdgeS000G032082P06AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_5d1e59971797a004 : q11EdgeS000G032082P06AtanP1 = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanP1_exact : (q11EdgeS000G032082P06AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS000G032082P06AtanP1 := by
  have hBridge1 : q11EdgeS000G032082P06AtanP1 = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d1e59971797a004
  have hBridge2 : q11EdgeS000G032082P06AtanP0 = N3.frac (1) (1) := rfl
  have hBridge3 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge10 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1994440524477572361961 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06AtanP0 * (q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1994440524477572361961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1994440524477572361961 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P06AtanP0 * (q11EdgeS000G032082P06AtanDown ^ 2)) = q11EdgeS000G032082P06AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06AtanDown ^ 2) 0 q11EdgeS000G032082P06AtanP0 q11EdgeS000G032082P06AtanP1 q11EdgeS000G032082P06AtanP0_exact hBridge19
private theorem root158SharedFracBridge_7bfd5fb1dd909140 : q11EdgeS000G032082P06AtanP2 = N3.frac (3977793005678373919902904376037008399765521) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanP2_exact : (q11EdgeS000G032082P06AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS000G032082P06AtanP2 := by
  have hBridge1 : q11EdgeS000G032082P06AtanP2 = N3.frac (3977793005678373919902904376037008399765521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7bfd5fb1dd909140
  have hBridge2 : q11EdgeS000G032082P06AtanP1 = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_5d1e59971797a004
  have hBridge3 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge10 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1994440524477572361961 : Int) * (1994440524477572361961 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (3977793005678373919902904376037008399765521 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06AtanP1 * (q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (3977793005678373919902904376037008399765521) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3977793005678373919902904376037008399765521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (3977793005678373919902904376037008399765521 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P06AtanP1 * (q11EdgeS000G032082P06AtanDown ^ 2)) = q11EdgeS000G032082P06AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06AtanDown ^ 2) 1 q11EdgeS000G032082P06AtanP1 q11EdgeS000G032082P06AtanP2 q11EdgeS000G032082P06AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e6748a90eb12135b : q11EdgeS000G032082P06AtanP3 = N3.frac (7933471568508395057392849150890916346868664210597420782539746681) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanP3_exact : (q11EdgeS000G032082P06AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS000G032082P06AtanP3 := by
  have hBridge1 : q11EdgeS000G032082P06AtanP3 = N3.frac (7933471568508395057392849150890916346868664210597420782539746681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6748a90eb12135b
  have hBridge2 : q11EdgeS000G032082P06AtanP2 = N3.frac (3977793005678373919902904376037008399765521) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_7bfd5fb1dd909140
  have hBridge3 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge10 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3977793005678373919902904376037008399765521 : Int) * (1994440524477572361961 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (7933471568508395057392849150890916346868664210597420782539746681 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06AtanP2 * (q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (7933471568508395057392849150890916346868664210597420782539746681) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7933471568508395057392849150890916346868664210597420782539746681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (7933471568508395057392849150890916346868664210597420782539746681 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P06AtanP2 * (q11EdgeS000G032082P06AtanDown ^ 2)) = q11EdgeS000G032082P06AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06AtanDown ^ 2) 2 q11EdgeS000G032082P06AtanP2 q11EdgeS000G032082P06AtanP3 q11EdgeS000G032082P06AtanP2_exact hBridge19
private theorem root158SharedFracBridge_f5a95068be90530d : q11EdgeS000G032082P06AtanP4 = N3.frac (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanP4_exact : (q11EdgeS000G032082P06AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS000G032082P06AtanP4 := by
  have hBridge1 : q11EdgeS000G032082P06AtanP4 = N3.frac (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5a95068be90530d
  have hBridge2 : q11EdgeS000G032082P06AtanP3 = N3.frac (7933471568508395057392849150890916346868664210597420782539746681) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_e6748a90eb12135b
  have hBridge3 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge10 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7933471568508395057392849150890916346868664210597420782539746681 : Int) * (1994440524477572361961 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06AtanP3 * (q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P06AtanP3 * (q11EdgeS000G032082P06AtanDown ^ 2)) = q11EdgeS000G032082P06AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06AtanDown ^ 2) 3 q11EdgeS000G032082P06AtanP3 q11EdgeS000G032082P06AtanP4 q11EdgeS000G032082P06AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a9eefbaa00ad1f61 : q11EdgeS000G032082P06AtanP5 = N3.frac (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanP5_exact : (q11EdgeS000G032082P06AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS000G032082P06AtanP5 := by
  have hBridge1 : q11EdgeS000G032082P06AtanP5 = N3.frac (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9eefbaa00ad1f61
  have hBridge2 : q11EdgeS000G032082P06AtanP4 = N3.frac (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_f5a95068be90530d
  have hBridge3 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge10 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15822837196023792092188597787572235389351252614597699791889060191292996614807780401441 : Int) * (1994440524477572361961 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06AtanP4 * (q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P06AtanP4 * (q11EdgeS000G032082P06AtanDown ^ 2)) = q11EdgeS000G032082P06AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06AtanDown ^ 2) 4 q11EdgeS000G032082P06AtanP4 q11EdgeS000G032082P06AtanP5 q11EdgeS000G032082P06AtanP4_exact hBridge19
private theorem root158SharedFracBridge_d0fca8f10fa33e67 : q11EdgeS000G032082P06AtanP6 = N3.frac (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanP6_exact : (q11EdgeS000G032082P06AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS000G032082P06AtanP6 := by
  have hBridge1 : q11EdgeS000G032082P06AtanP6 = N3.frac (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0fca8f10fa33e67
  have hBridge2 : q11EdgeS000G032082P06AtanP5 = N3.frac (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_a9eefbaa00ad1f61
  have hBridge3 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hInt4 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt5 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44659159469 : Int) * (44659159469 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1994440524477572361961 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS000G032082P06AtanDown ^ 2) = (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanDown) := pow_two q11EdgeS000G032082P06AtanDown
  have hBridge10 : (q11EdgeS000G032082P06AtanDown ^ 2) = N3.frac (1994440524477572361961) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31557707715960932349441132025289312341072547671511756600757308475200001031599750583058247389399983137985801 : Int) * (1994440524477572361961 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS000G032082P06AtanP5 * (q11EdgeS000G032082P06AtanDown ^ 2)) = N3.frac (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS000G032082P06AtanP5 * (q11EdgeS000G032082P06AtanDown ^ 2)) = q11EdgeS000G032082P06AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS000G032082P06AtanDown ^ 2) 5 q11EdgeS000G032082P06AtanP5 q11EdgeS000G032082P06AtanP6 q11EdgeS000G032082P06AtanP5_exact hBridge19
def q11EdgeS000G032082P06AtanSeries : QI := ⟨((6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Rat) / (45045 * 2 ^ 520)), ((6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G032082P06AtanShifted : QI := ⟨((6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Rat) / (45045 * 2 ^ 520)), ((6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS000G032082P06AtanPositive : QI := ⟨((4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807 : Rat) / (859165191650390625 * 2 ^ 520)), ((4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS000G032082P06AtanValue : QI := ⟨((841237100715 : Rat) / 549755813888), ((210309275179 : Rat) / 137438953472)⟩
private theorem root158SharedFracBridge_93a303840068e1cc : q11EdgeS000G032082P06AtanSeries.lo = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_574e1792fcfd5cb0 : q11EdgeS000G032082P06AtanSeries.hi = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanSeries_exact : atser q11EdgeS000G032082P06AtanRatio = q11EdgeS000G032082P06AtanSeries := by
  refine q11Atser082_exact q11EdgeS000G032082P06AtanRatio q11EdgeS000G032082P06AtanDown q11EdgeS000G032082P06AtanUp q11EdgeS000G032082P06AtanH0 q11EdgeS000G032082P06AtanP6 q11EdgeS000G032082P06AtanSeries
    q11EdgeS000G032082P06AtanDown_exact q11EdgeS000G032082P06AtanUp_exact q11EdgeS000G032082P06AtanH0_exact q11EdgeS000G032082P06AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P06AtanDown = N3.frac (44659159469) (1099511627776) := rfl
  have hBridge5 : q11EdgeS000G032082P06AtanUp = N3.frac (22329579735) (549755813888) := rfl
  have hBridge6 : q11EdgeS000G032082P06AtanH0 = N3.frac (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_24c44d054d4a4b61
  have hBridge7 : q11EdgeS000G032082P06AtanP6 = N3.frac (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_d0fca8f10fa33e67
  have hInt8 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt9 : 0 < (1099511627776 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1099511627775 rfl
  have hInt10 : (0 : Int) * 1099511627776 ≤ (44659159469 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 44659159469 rfl
  have hBridge11 : (0 : Rat) ≤ q11EdgeS000G032082P06AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (44659159469 : Int) * (8942580277882989801574484738908991302947563030045907527455553612383312722624391741727788467599749617085317715227073801068013 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (399368118694310775271015581236443471676269307103749022659465064585105376034179274982947966763236357813884890822856618428128375081965097 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanH0) = N3.frac (399368118694310775271015581236443471676269307103749022659465064585105376034179274982947966763236357813884890822856618428128375081965097) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44659159469 : Int) * (62939971128331054090534259424593531796771455179080370730514505463511331352098694995674725930166148531912377312781175563650515761 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (2810846207594392408454034255050738717017938516189736229221687323912624307541875007638629850568159384952215093946392211398354343154596890909 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanP6) = N3.frac (2810846207594392408454034255050738717017938516189736229221687323912624307541875007638629850568159384952215093946392211398354343154596890909) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (2810846207594392408454034255050738717017938516189736229221687323912624307541875007638629850568159384952215093946392211398354343154596890909 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (2810846207594392408454034255050738717017938516189736229221687323912624307541875007638629850568159384952215093946392211398354343154596890909 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanP6) / (13 : Rat)) = N3.frac (2810846207594392408454034255050738717017938516189736229221687323912624307541875007638629850568159384952215093946392211398354343154596890909) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((399368118694310775271015581236443471676269307103749022659465064585105376034179274982947966763236357813884890822856618428128375081965097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (2810846207594392408454034255050738717017938516189736229221687323912624307541875007638629850568159384952215093946392211398354343154596890909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanH0) - ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanP6) / (13 : Rat))) = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((399368118694310775271015581236443471676269307103749022659465064585105376034179274982947966763236357813884890822856618428128375081965097 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (2810846207594392408454034255050738717017938516189736229221687323912624307541875007638629850568159384952215093946392211398354343154596890909 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6276483592866138113556619891504507637023420002426278182780200383647397144051462381880747696930800545588648202055242333556204715570858143687111410512359837407621 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanH0) + ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanP6) / (13 : Rat))) = N3.frac (6276483592866138113556619891504507637023420002426278182780200383647397144051462381880747696930800545588648202055242333556204715570858143687111410512359837407621) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt42 : ((22329579735 : Int) * 1099511627776 - (44659159469 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := rfl
  have hBridge43 : (q11EdgeS000G032082P06AtanUp - q11EdgeS000G032082P06AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((6276483592866138113556619891504507637023420002426278182780200383647397144051462381880747696930800545588648202055242333556204715570858143687111410512359837407621 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanH0) + ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P06AtanUp - q11EdgeS000G032082P06AtanDown)) = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := rfl
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS000G032082P06AtanSeries.lo = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a303840068e1cc
  have hBridge52 : q11EdgeS000G032082P06AtanSeries.hi = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_574e1792fcfd5cb0
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanH0) - ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanP6) / (13 : Rat))) = q11EdgeS000G032082P06AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanH0) + ((q11EdgeS000G032082P06AtanDown * q11EdgeS000G032082P06AtanP6) / (13 : Rat))) + (q11EdgeS000G032082P06AtanUp - q11EdgeS000G032082P06AtanDown)) = q11EdgeS000G032082P06AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_5655e30543ac04e1 : q11EdgeS000G032082P06AtanShifted.lo = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_86f369aba388a244 : q11EdgeS000G032082P06AtanShifted.hi = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanShifted_exact : atanS q11EdgeS000G032082P06AtanReduced = q11EdgeS000G032082P06AtanShifted := by
  refine q11AtanS082_exact q11EdgeS000G032082P06AtanReduced q11EdgeS000G032082P06AtanRatio q11EdgeS000G032082P06AtanIndex q11EdgeS000G032082P06AtanSeries q11EdgeS000G032082P06AtanShifted
    q11EdgeS000G032082P06AtanIndex_exact q11EdgeS000G032082P06AtanRatio_exact q11EdgeS000G032082P06AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P06AtanSeries.lo = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_93a303840068e1cc
  have hBridge5 : q11EdgeS000G032082P06AtanSeries.hi = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_574e1792fcfd5cb0
  have hInt6 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS000G032082P06AtanSeries.lo) = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS000G032082P06AtanSeries.hi) = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS000G032082P06AtanShifted.lo = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5655e30543ac04e1
  have hBridge17 : q11EdgeS000G032082P06AtanShifted.hi = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86f369aba388a244
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS000G032082P06AtanSeries.lo) = q11EdgeS000G032082P06AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS000G032082P06AtanSeries.hi) = q11EdgeS000G032082P06AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS000G032082P06AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1e586da5b1c47769 : q11EdgeS000G032082P06AtanPositive.lo = N3.frac (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_f44636585a4ef638 : q11EdgeS000G032082P06AtanPositive.hi = N3.frac (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS000G032082P06AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS000G032082P06AtanPositive_exact : atanP q11EdgeS000G032082P06AtanMagnitude = q11EdgeS000G032082P06AtanPositive := by
  refine q11AtanP082_exact q11EdgeS000G032082P06AtanMagnitude q11EdgeS000G032082P06AtanReduced q11EdgeS000G032082P06AtanShifted q11EdgeS000G032082P06AtanPositive
    q11EdgeS000G032082P06AtanReduced_exact q11EdgeS000G032082P06AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P06AtanMagnitude = N3.frac (1117138075965941) (45375097656250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45375097656250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45375097656249 rfl
  have hInt7 : (1 : Int) * 45375097656250 < (1117138075965941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 1071762978309690 rfl
  have hBridge8 : (1 : Rat) < q11EdgeS000G032082P06AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS000G032082P06AtanShifted.lo = N3.frac (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_5655e30543ac04e1
  have hBridge24 : q11EdgeS000G032082P06AtanShifted.hi = N3.frac (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_86f369aba388a244
  have hInt25 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6276483593006757277005603761567091684239453178668723786116544009137847869297787251855884039289119734001143197896136737668568476899183597751584951323981678385541 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807 : Int) * 100000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P06AtanShifted.hi) = N3.frac (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := rfl
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt42 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt43 : ((314159265358979323847 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) - (6276483592866138094077455672875368246436962614924658873845886466452525075545169227166261245665606742652943337617897795837354114522360118696515812451003383408251 : Int) * 200000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249 : Int) * 200000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P06AtanShifted.lo) = N3.frac (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS000G032082P06AtanPositive.lo = N3.frac (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e586da5b1c47769
  have hBridge46 : q11EdgeS000G032082P06AtanPositive.hi = N3.frac (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44636585a4ef638
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS000G032082P06AtanShifted.hi) = q11EdgeS000G032082P06AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt52 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt53 : (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS000G032082P06AtanShifted.lo) = q11EdgeS000G032082P06AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS000G032082P06AtanValue_exact : atanI q11EdgeS000G032082P06AtanArgument = q11EdgeS000G032082P06AtanValue := by
  refine q11AtanI082_exact q11EdgeS000G032082P06AtanArgument q11EdgeS000G032082P06AtanMagnitude q11EdgeS000G032082P06AtanPositive q11EdgeS000G032082P06AtanValue
    q11EdgeS000G032082P06AtanMagnitude_exact q11EdgeS000G032082P06AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P06AtanArgument = N3.frac (1117138075965941) (45375097656250) := rfl
  have hInt5 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt6 : 0 < (45375097656250 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 45375097656249 rfl
  have hInt7 : (0 : Int) * 45375097656250 ≤ (1117138075965941 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 1117138075965941 rfl
  have hBridge8 : (0 : Rat) ≤ q11EdgeS000G032082P06AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS000G032082P06AtanPositive.lo = N3.frac (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1e586da5b1c47769
  have hBridge10 : q11EdgeS000G032082P06AtanPositive.hi = N3.frac (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_f44636585a4ef638
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1682474201430 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 658541021616360300603369295137770324714155029902599934821815342331611249475267781066196243055835635760423135429572797558182559590625507092148957024824735680112748749737951232 rfl
  have hInt13 : (4512560171692184124210886988787818695821626973044321335554520576488357814433402823429133069283761044706798423711378313552368862560269485835731649336595530668572376860247561807 : Int) * 1099511627776 < ((1682474201430 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 2290456577037273910091513302734213751517817789377597134023681851186195687705703525428141783120571419416810678300946070414021266831562643509594713480444102719887251250262048767 rfl
  have hBridge14 : (rdn q11EdgeS000G032082P06AtanPositive.lo) = N3.frac (1682474201430) 1099511627776 := root129_rdn_cert (1682474201430 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt16 : ((1682474201432 : Int)-1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) < (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 658541446336328044884601092705529722149318626227583471065205603494591050897232589211007074679723930849463947916657548017735758307394211305426317561003763385878453218101428223 rfl
  have hInt17 : (4512560171694866222288684117754973803783870813595328001851487354774771212683373298454065068020407344708283325288607374543724665921082562182716026982976839901830309385137187249 : Int) * 1099511627776 ≤ (1682474201432 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2290456152317306165810281505166454354082654193052613597780291590023215886283738717283330951496683124327769865813861319954468068114793939296317352944265075014121546781898571776 rfl
  have hBridge18 : (rup q11EdgeS000G032082P06AtanPositive.hi) = N3.frac (1682474201432) 1099511627776 := root129_rup_cert (1682474201432 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS000G032082P06AtanValue.lo = N3.frac (841237100715) (549755813888) := rfl
  have hBridge20 : q11EdgeS000G032082P06AtanValue.hi = N3.frac (210309275179) (137438953472) := rfl
  have hInt21 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt22 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt23 : (1682474201430 : Int) * 549755813888 = (841237100715 : Int) * 1099511627776 := rfl
  have hBridge24 : (rdn q11EdgeS000G032082P06AtanPositive.lo) = q11EdgeS000G032082P06AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt26 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (1682474201432 : Int) * 137438953472 = (210309275179 : Int) * 1099511627776 := rfl
  have hBridge28 : (rup q11EdgeS000G032082P06AtanPositive.hi) = q11EdgeS000G032082P06AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS000G032082P06 : EV := ⟨⟨((-461157737595 : Rat) / 549755813888), ((-230578868797 : Rat) / 274877906944)⟩, ⟨((93658464301 : Rat) / 274877906944), ((374633857205 : Rat) / 1099511627776)⟩, ⟨((841237100715 : Rat) / 549755813888), ((210309275179 : Rat) / 137438953472)⟩⟩
theorem q11EdgeS000G032082P06AtU_exact : edge q11EdgeS000G032082P06U q11EdgeS000G032082Y = q11EdgeS000G032082P06 := by
  refine q11Edge082_exact q11EdgeS000G032082P06U q11EdgeS000G032082Y q11EdgeS000G032082P06LogArgument q11EdgeS000G032082P06AtanArgument q11EdgeS000G032082P06LogValue q11EdgeS000G032082P06AtanValue q11EdgeS000G032082P06
    q11EdgeS000G032082P06LogArgument_exact q11EdgeS000G032082P06AtanArgument_exact q11EdgeS000G032082P06LogValue_exact q11EdgeS000G032082P06AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS000G032082P06U = N3.frac (3351414227897823) (2385667853775625) := rfl
  have hBridge5 : q11EdgeS000G032082Y = N3.frac (217800468750) (3817068566041) := rfl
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
  have hInt17 : 0 < (2385667853775625 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2385667853775624 rfl
  have hInt18 : (0 : Int) * 2385667853775625 ≤ (3351414227897823 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 3351414227897823 rfl
  have hBridge19 : (0 : Rat) ≤ q11EdgeS000G032082P06U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 0 rfl
  have hInt21 : 0 < (3817068566041 : Int) := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 3817068566040 rfl
  have hInt22 : (0 : Int) * 3817068566041 ≤ (217800468750 : Int) * 1 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 217800468750 rfl
  have hBridge23 : (0 : Rat) ≤ q11EdgeS000G032082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS000G032082P06LogValue.lo = N3.frac (93658464301) (137438953472) := rfl
  have hBridge25 : q11EdgeS000G032082P06LogValue.hi = N3.frac (374633857205) (549755813888) := rfl
  have hInt26 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt27 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt28 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt29 : (1 : Int) * (93658464301 : Int) * (274877906944 : Int) = (93658464301 : Int) * 2 * 137438953472 := rfl
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.lo) = N3.frac (93658464301) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt32 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt33 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt34 : (1 : Int) * (374633857205 : Int) * (1099511627776 : Int) = (374633857205 : Int) * 2 * 549755813888 := rfl
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.hi) = N3.frac (374633857205) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS000G032082P06AtanValue.lo = N3.frac (841237100715) (549755813888) := rfl
  have hBridge37 : q11EdgeS000G032082P06AtanValue.hi = N3.frac (210309275179) (137438953472) := rfl
  have hInt38 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt39 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt40 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt41 : ((93658464301 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-181219442643 : Int) * 274877906944 * 1 := rfl
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.lo) - (1 : Rat)) = N3.frac (-181219442643) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt44 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt45 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt46 : (3351414227897823 : Int) * (-181219442643 : Int) * (655767386309428447805440000 : Int) = (-607341418445463665613066189 : Int) * 2385667853775625 * 274877906944 := rfl
  have hBridge47 : (q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.lo) - (1 : Rat))) = N3.frac (-607341418445463665613066189) (655767386309428447805440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt49 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt50 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt51 : (217800468750 : Int) * (841237100715 : Int) * (1049227818095085516488704 : Int) = (91610917432808980078125 : Int) * 3817068566041 * 549755813888 := rfl
  have hBridge52 : (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.lo) = N3.frac (91610917432808980078125) (1049227818095085516488704) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (655767386309428447805440000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt54 : (1049227818095085516488704 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt55 : (40985461644339277987840000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt56 : ((-607341418445463665613066189 : Int) * 1049227818095085516488704 + (91610917432808980078125 : Int) * 655767386309428447805440000) * (40985461644339277987840000 : Int) = (-34380287190622378316514879 : Int) * 655767386309428447805440000 * 1049227818095085516488704 := rfl
  have hBridge57 : ((q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.lo)) = N3.frac (-34380287190622378316514879) (40985461644339277987840000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt59 : (1 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt60 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt61 : ((374633857205 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-724877770571 : Int) * 1099511627776 * 1 := rfl
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.hi) - (1 : Rat)) = N3.frac (-724877770571) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (2385667853775625 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt64 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt65 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt66 : (3351414227897823 : Int) * (-724877770571 : Int) * (2623069545237713791221760000 : Int) = (-2429365673778503248224366933 : Int) * 2385667853775625 * 1099511627776 := rfl
  have hBridge67 : (q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.hi) - (1 : Rat))) = N3.frac (-2429365673778503248224366933) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (3817068566041 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt69 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt70 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt71 : (217800468750 : Int) * (210309275179 : Int) * (262306954523771379122176 : Int) = (22902729358229470078125 : Int) * 3817068566041 * 137438953472 := rfl
  have hBridge72 : (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.hi) = N3.frac (22902729358229470078125) (262306954523771379122176) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt74 : (262306954523771379122176 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt75 : (2623069545237713791221760000 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt76 : ((-2429365673778503248224366933 : Int) * 262306954523771379122176 + (22902729358229470078125 : Int) * 2623069545237713791221760000) * (2623069545237713791221760000 : Int) = (-2200338380196208547443116933 : Int) * 2623069545237713791221760000 * 262306954523771379122176 := rfl
  have hBridge77 : ((q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.hi)) = N3.frac (-2200338380196208547443116933) (2623069545237713791221760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (40985461644339277987840000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt79 : (-922315475190 : Int) * 40985461644339277987840000 ≤ (-34380287190622378316514879 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 12726765612395489075920896 rfl
  have hInt80 : (-34380287190622378316514879 : Int) * 1099511627776 < ((-922315475190 : Int)+1) * 40985461644339277987840000 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 28258696031943788911919103 rfl
  have hBridge81 : (rdn ((q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.lo))) = N3.frac (-922315475190) 1099511627776 := root129_rdn_cert (-922315475190 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2623069545237713791221760000 : Nat) := Nat.le_of_ble_eq_true rfl
  have hInt83 : ((-922315475188 : Int)-1) * 2623069545237713791221760000 < (-2200338380196208547443116933 : Int) * 1099511627776 := Li2Lean.P0.Q11CA.LitFacts.intLt _ _ 2175705051930289506973908991 rfl
  have hInt84 : (-2200338380196208547443116933 : Int) * 1099511627776 ≤ (-922315475188 : Int) * 2623069545237713791221760000 := Li2Lean.P0.Q11CA.LitFacts.intLe _ _ 447364493307424284247851008 rfl
  have hBridge85 : (rup ((q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.hi))) = N3.frac (-922315475188) 1099511627776 := root129_rup_cert (-922315475188 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS000G032082P06.g.lo = N3.frac (-461157737595) (549755813888) := rfl
  have hInt87 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt88 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt89 : (-922315475190 : Int) * 549755813888 = (-461157737595 : Int) * 1099511627776 := rfl
  have hBridge90 : (rdn ((q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.lo) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.lo))) = q11EdgeS000G032082P06.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS000G032082P06.g.hi = N3.frac (-230578868797) (274877906944) := rfl
  have hInt92 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt93 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt94 : (-922315475188 : Int) * 274877906944 = (-230578868797 : Int) * 1099511627776 := rfl
  have hBridge95 : (rup ((q11EdgeS000G032082P06U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.hi) - (1 : Rat))) + (q11EdgeS000G032082Y * q11EdgeS000G032082P06AtanValue.hi))) = q11EdgeS000G032082P06.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS000G032082P06.l.lo = N3.frac (93658464301) (274877906944) := rfl
  have hInt97 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt98 : (274877906944 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt99 : (93658464301 : Int) * 274877906944 = (93658464301 : Int) * 274877906944 := rfl
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.lo) = q11EdgeS000G032082P06.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS000G032082P06.l.hi = N3.frac (374633857205) (1099511627776) := rfl
  have hInt102 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt103 : (1099511627776 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt104 : (374633857205 : Int) * 1099511627776 = (374633857205 : Int) * 1099511627776 := rfl
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS000G032082P06LogValue.hi) = q11EdgeS000G032082P06.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS000G032082P06.a.lo = N3.frac (841237100715) (549755813888) := rfl
  have hInt107 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt108 : (549755813888 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt109 : (841237100715 : Int) * 549755813888 = (841237100715 : Int) * 549755813888 := rfl
  have hBridge110 : q11EdgeS000G032082P06AtanValue.lo = q11EdgeS000G032082P06.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS000G032082P06.a.hi = N3.frac (210309275179) (137438953472) := rfl
  have hInt112 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt113 : (137438953472 : Int) ≠ 0 := Li2Lean.P0.Q11CA.LitFacts.intNe0 _ rfl
  have hInt114 : (210309275179 : Int) * 137438953472 = (210309275179 : Int) * 137438953472 := rfl
  have hBridge115 : q11EdgeS000G032082P06AtanValue.hi = q11EdgeS000G032082P06.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS000G032082P06_exact : edge (q11EdgeS000G032082X - pinnedEdge 6) q11EdgeS000G032082Y = q11EdgeS000G032082P06 := by
  rw [q11EdgeS000G032082P06U_exact]
  exact q11EdgeS000G032082P06AtU_exact

end Li2Lean.P0.Q11Data
end
