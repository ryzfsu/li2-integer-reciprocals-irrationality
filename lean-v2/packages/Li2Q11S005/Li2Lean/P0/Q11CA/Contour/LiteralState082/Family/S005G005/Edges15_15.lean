/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G005.Coordinates
-- ROOT-158 N3 literal encoding shape=LiteralState082 generator_sha256=ffe575e50e7a4914aee3ed00f793399555b3f61f230d20872b76ae9719eaf364
import Li2Lean.P0.Q11CA.Contour.LiteralState082.DyadicCertificate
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
private theorem root129_rdn_floor (x : Rat) :
    rdn x = (((⌊x * (1099511627776 : Rat)⌋ : Int) : Rat) / 1099511627776) := by
  have hx : x * (1099511627776 : Rat) =
      ((x.num * (1099511627776 : Int) : Int) : Rat) / (x.den : Rat) := by
    rw [Int.cast_mul]
    calc
      x * (1099511627776 : Rat) = ((x.num : Rat) / x.den) * 1099511627776 :=
        (congrArg (fun r : Rat => r * (1099511627776 : Rat)) (Rat.num_div_den x)).symm
      _ = _ := by push_cast <;> ring
  change ((x.num * 1099511627776 / (x.den : Int) : Int) : Rat) / 1099511627776 = _
  rw [hx, Rat.floor_intCast_div_natCast]

private theorem root129_rdn_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : m * (b : Int) ≤ a * 1099511627776)
    (hu : a * 1099511627776 < (m + 1) * (b : Int)) :
    rdn x = N3.frac m 1099511627776 := by
  rw [root129_rdn_floor, N3.floor_mul m hd h hl hu]
  rfl

private theorem root129_rup_cert {x : Rat} {a : Int} {b : Nat} (m : Int)
    (hd : 0 < b) (h : x = N3.frac a b)
    (hl : (m - 1) * (b : Int) < a * 1099511627776)
    (hu : a * 1099511627776 ≤ m * (b : Int)) :
    rup x = N3.frac m 1099511627776 := by
  have hn : -x = N3.frac (-a) b := (congrArg (fun u : Rat => -u) h).trans (N3.neg a b)
  have hnlo : (-m) * (b : Int) ≤ (-a) * 1099511627776 := by nlinarith only [hu]
  have hnhi : (-a) * 1099511627776 < (-m + 1) * (b : Int) := by nlinarith only [hl]
  rw [rup, root129_rdn_cert (-m) hd hn hnlo hnhi, N3.neg, neg_neg]

private theorem root129_pow2z_nonneg (k : Int) (h : 0 ≤ k) :
    pow2z k = (2 : Rat) ^ k.toNat := by rw [pow2z, if_pos h]

private theorem root129_pow2z_neg (k : Int) (h : k < 0) :
    pow2z k = 1 / (2 : Rat) ^ (-k).toNat := by rw [pow2z, if_neg (not_le_of_gt h)]

private theorem root129_logRed_upper (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : (4 : Rat) / 3 < q / pow2z k) : logRed q = k + 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_pos hu]

private theorem root129_logRed_lower (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : q / pow2z k < (2 : Rat) / 3) :
    logRed q = k - 1 := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_pos hl]

private theorem root129_logRed_middle (q : Rat) (k : Int)
    (hk : (Nat.log2 q.num.natAbs : Int) - (Nat.log2 q.den : Int) = k)
    (hu : q / pow2z k ≤ (4 : Rat) / 3) (hl : (2 : Rat) / 3 ≤ q / pow2z k) :
    logRed q = k := by
  unfold logRed
  dsimp only
  rw [hk, if_neg (not_lt_of_ge hu), if_neg (not_lt_of_ge hl)]

private theorem root129_logRed_zero : logRed (0 : Rat) = -1 := by
  change logRed (0 : Rat) = (0 : Int) - 1
  apply root129_logRed_lower
  · rfl
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.le (a := 0) (b := 1) (c := 4) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))
  · simpa only [zero_div, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_ofNat] using
      (N3.lt (a := 0) (b := 1) (c := 2) (d := 3)
        (by decide +kernel) (by decide +kernel) (by decide +kernel))

def q11EdgeS005G005082E2U : Rat := ((-254959240577414729399 : Rat) / 356375797868763245000)
def q11EdgeS005G005082E2LogArgument : Rat := ((229014278676528308099057163246920394901201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082E2AtanArgument : Rat := ((-254959240577414729399 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082E2U_exact : q11EdgeS005G005082X - 2 = q11EdgeS005G005082E2U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 1 - (2 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (-254959240577414729399 : Int) * 356375797868763245000 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - (2 : Rat)) = N3.frac (-254959240577414729399) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082E2U = N3.frac (-254959240577414729399) (356375797868763245000) := by simp only [q11EdgeS005G005082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-254959240577414729399 : Int) * 356375797868763245000 = (-254959240577414729399 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - (2 : Rat)) = q11EdgeS005G005082E2U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082E2LogArgument_exact : q11EdgeS005G005082E2U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082E2LogArgument := by
  have hBridge1 : q11EdgeS005G005082E2U = N3.frac (-254959240577414729399) (356375797868763245000) := by simp only [q11EdgeS005G005082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-254959240577414729399 : Int) * (-254959240577414729399 : Int) * (127003709306597597437112105862930025000000 : Int) = (65004214355812041478157163246920394901201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2U * q11EdgeS005G005082E2U) = N3.frac (65004214355812041478157163246920394901201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2U ^ 2) = (q11EdgeS005G005082E2U * q11EdgeS005G005082E2U) := pow_two q11EdgeS005G005082E2U
  have hBridge8 : (q11EdgeS005G005082E2U ^ 2) = N3.frac (65004214355812041478157163246920394901201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (80996312094000000 : Int) * (80996312094000000 : Int) * (5080148372263903897484484234517201 : Int) = (6560402572828650664836000000000000 : Int) * 71275159573752649 * 71275159573752649 := by decide +kernel
  have hBridge14 : (q11EdgeS005G005082Y * q11EdgeS005G005082Y) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G005082Y ^ 2) = (q11EdgeS005G005082Y * q11EdgeS005G005082Y) := pow_two q11EdgeS005G005082Y
  have hBridge16 : (q11EdgeS005G005082Y ^ 2) = N3.frac (6560402572828650664836000000000000) (5080148372263903897484484234517201) := hBridge15.trans hBridge14
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5080148372263903897484484234517201 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((65004214355812041478157163246920394901201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (229014278676528308099057163246920394901201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082E2U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (229014278676528308099057163246920394901201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082E2LogArgument = N3.frac (229014278676528308099057163246920394901201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (229014278676528308099057163246920394901201 : Int) * 127003709306597597437112105862930025000000 = (229014278676528308099057163246920394901201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082E2U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082E2LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082E2AtanArgument_exact : q11EdgeS005G005082E2U / q11EdgeS005G005082Y = q11EdgeS005G005082E2AtanArgument := by
  have hBridge1 : q11EdgeS005G005082E2U = N3.frac (-254959240577414729399) (356375797868763245000) := by simp only [q11EdgeS005G005082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-254959240577414729399 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (-254959240577414729399 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E2U / q11EdgeS005G005082Y) = N3.frac (-254959240577414729399) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082E2AtanArgument = N3.frac (-254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-254959240577414729399 : Int) * 404981560470000000000 = (-254959240577414729399 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082E2U / q11EdgeS005G005082Y) = q11EdgeS005G005082E2AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082E2LogK : Int := 1
def q11EdgeS005G005082E2LogDown : Rat := ((991324834945 : Rat) / 1099511627776)
def q11EdgeS005G005082E2LogUp : Rat := ((495662417473 : Rat) / 549755813888)
def q11EdgeS005G005082E2LogY : Rat := ((-108186792831 : Rat) / 2090836462721)
theorem q11EdgeS005G005082E2LogK_exact : logRed q11EdgeS005G005082E2LogArgument = q11EdgeS005G005082E2LogK := by
  have hBridge1 : q11EdgeS005G005082E2LogArgument = N3.frac (229014278676528308099057163246920394901201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-60268855838398858364449529274225436461199 : Int) * 229014278676528308099057163246920394901201 + (108677365581271072270528899998316374801867 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082E2LogArgument.num = (229014278676528308099057163246920394901201 : Int) ∧ q11EdgeS005G005082E2LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (-60268855838398858364449529274225436461199) (108677365581271072270528899998316374801867) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 229014278676528308099057163246920394901201 := by decide +kernel
  have hInt6 : (229014278676528308099057163246920394901201 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 229014278676528308099057163246920394901201 = 137 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (229014278676528308099057163246920394901201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (229014278676528308099057163246920394901201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082E2LogArgument / pow2z (1 : Int)) = N3.frac (229014278676528308099057163246920394901201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
  have hBridge23 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge24 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge30 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge23 hBridge24).trans (N3.div hInt25 hInt28 hInt26 hInt27 hInt29)
  have hBridge31 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge32 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt33 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge38 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge32).trans (N3.div hInt33 hInt36 hInt34 hInt35 hInt37)
  have hInt39 : 0 < (254007418613195194874224211725860050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (229014278676528308099057163246920394901201 : Int) * 3 ≤ (4 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082E2LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (254007418613195194874224211725860050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 254007418613195194874224211725860050000000 ≤ (229014278676528308099057163246920394901201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082E2LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082E2LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082E2LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 229014278676528308099057163246920394901201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082E2LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082E2LogDown_exact : rdn (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK) = q11EdgeS005G005082E2LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G005082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogArgument = N3.frac (229014278676528308099057163246920394901201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (229014278676528308099057163246920394901201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (229014278676528308099057163246920394901201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK) = N3.frac (229014278676528308099057163246920394901201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : (991324834945 : Int) * 254007418613195194874224211725860050000000 ≤ (229014278676528308099057163246920394901201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (229014278676528308099057163246920394901201 : Int) * 1099511627776 < ((991324834945 : Int)+1) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK)) = N3.frac (991324834945) 1099511627776 := root129_rdn_cert (991324834945 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082E2LogDown = N3.frac (991324834945) (1099511627776) := by simp only [q11EdgeS005G005082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (991324834945 : Int) * 1099511627776 = (991324834945 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK)) = q11EdgeS005G005082E2LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082E2LogUp_exact : rup (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK) = q11EdgeS005G005082E2LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082E2LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082E2LogK]
  have hBridge8 : pow2z q11EdgeS005G005082E2LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogArgument = N3.frac (229014278676528308099057163246920394901201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (229014278676528308099057163246920394901201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (229014278676528308099057163246920394901201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK) = N3.frac (229014278676528308099057163246920394901201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : ((991324834946 : Int)-1) * 254007418613195194874224211725860050000000 < (229014278676528308099057163246920394901201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (229014278676528308099057163246920394901201 : Int) * 1099511627776 ≤ (991324834946 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK)) = N3.frac (991324834946) 1099511627776 := root129_rup_cert (991324834946 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082E2LogUp = N3.frac (495662417473) (549755813888) := by simp only [q11EdgeS005G005082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (991324834946 : Int) * 549755813888 = (495662417473 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082E2LogArgument / pow2z q11EdgeS005G005082E2LogK)) = q11EdgeS005G005082E2LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082E2LogY_exact : logCoordinate q11EdgeS005G005082E2LogDown = q11EdgeS005G005082E2LogY := by
  have hBridge1 : q11EdgeS005G005082E2LogDown = N3.frac (991324834945) (1099511627776) := by simp only [q11EdgeS005G005082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((991324834945 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-108186792831 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082E2LogDown - (1 : Rat)) = N3.frac (-108186792831) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((991324834945 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2090836462721 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082E2LogDown + (1 : Rat)) = N3.frac (2090836462721) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-108186792831 : Int) * 1099511627776 * (2090836462721 : Int) = (-108186792831 : Int) * 1099511627776 * (2090836462721 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082E2LogDown - (1 : Rat)) / (q11EdgeS005G005082E2LogDown + (1 : Rat))) = N3.frac (-108186792831) (2090836462721) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082E2LogDown = ((q11EdgeS005G005082E2LogDown - (1 : Rat)) / (q11EdgeS005G005082E2LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082E2LogDown = N3.frac (-108186792831) (2090836462721) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-108186792831 : Int) * 2090836462721 = (-108186792831 : Int) * 2090836462721 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082E2LogDown = q11EdgeS005G005082E2LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082E2LogH0 : Rat := ((615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892 : Rat) / 614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385)
def q11EdgeS005G005082E2LogH1 : Rat := ((140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361 : Rat) / 421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955)
def q11EdgeS005G005082E2LogH2 : Rat := ((6445292058576862106967149263459961404658546324224190020407342754311625573472 : Rat) / 32164819692692697831393931963272154274332208349367980781934189438045620243585)
def q11EdgeS005G005082E2LogH3 : Rat := ((210658194300923247158084087903109486908744215495991 : Rat) / 1471536322084001225713976494567817777359407534082637)
def q11EdgeS005G005082E2LogH4 : Rat := ((48192907691567819266913300 : Rat) / 432788114270522698649660259)
def q11EdgeS005G005082E2LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082E2LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082E2LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082E2LogP1 : Rat := ((11704382143057712994561 : Rat) / 4371597113843663622723841)
def q11EdgeS005G005082E2LogP2 : Rat := ((136992561350728262334920979838187198015582721 : Rat) / 19110861325766249684597097332049581524148149793281)
def q11EdgeS005G005082E2LogP3 : Rat := ((1603413288805202084666400640751665545614557523830924258570318580481 : Rat) / 83544986214786228133490732372135465647616125582773976056971920618300312321)
def q11EdgeS005G005082E2LogP4 : Rat := ((18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841 : Rat) / 365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961)
def q11EdgeS005G005082E2LogP5 : Rat := ((219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801 : Rat) / 1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201)
def q11EdgeS005G005082E2LogP6 : Rat := ((2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361 : Rat) / 6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041)
theorem q11EdgeS005G005082E2LogH6_exact : hsum (q11EdgeS005G005082E2LogY ^ 2) 6 0 = q11EdgeS005G005082E2LogH6 := by
  have hBridge1 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge8 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082E2LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082E2LogH5_exact : hsum (q11EdgeS005G005082E2LogY ^ 2) 5 1 = q11EdgeS005G005082E2LogH5 := by
  have hBridge1 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge8 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E2LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E2LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11704382143057712994561 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4371597113843663622723841 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH6)) = q11EdgeS005G005082E2LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 5 0 q11EdgeS005G005082E2LogH6 q11EdgeS005G005082E2LogH5 q11EdgeS005G005082E2LogH6_exact hBridge32
theorem q11EdgeS005G005082E2LogH4_exact : hsum (q11EdgeS005G005082E2LogY ^ 2) 4 2 = q11EdgeS005G005082E2LogH4 := by
  have hBridge1 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge8 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogH4 = N3.frac (48192907691567819266913300) (432788114270522698649660259) := by simp only [q11EdgeS005G005082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E2LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E2LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (48087568252280299849962251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11704382143057712994561 : Int) * (1 : Int) * (48087568252280299849962251 : Int) = (11704382143057712994561 : Int) * 4371597113843663622723841 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH5) = N3.frac (11704382143057712994561) (48087568252280299849962251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (48087568252280299849962251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (432788114270522698649660259 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 48087568252280299849962251 + (11704382143057712994561 : Int) * 9) * (432788114270522698649660259 : Int) = (48192907691567819266913300 : Int) * 9 * 48087568252280299849962251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH5)) = N3.frac (48192907691567819266913300) (432788114270522698649660259) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (432788114270522698649660259 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (432788114270522698649660259 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (48192907691567819266913300 : Int) * 432788114270522698649660259 = (48192907691567819266913300 : Int) * 432788114270522698649660259 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH5)) = q11EdgeS005G005082E2LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 4 1 q11EdgeS005G005082E2LogH5 q11EdgeS005G005082E2LogH4 q11EdgeS005G005082E2LogH5_exact hBridge32
theorem q11EdgeS005G005082E2LogH3_exact : hsum (q11EdgeS005G005082E2LogY ^ 2) 3 3 = q11EdgeS005G005082E2LogH3 := by
  have hBridge1 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge8 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogH3 = N3.frac (210658194300923247158084087903109486908744215495991) (1471536322084001225713976494567817777359407534082637) := by simp only [q11EdgeS005G005082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E2LogH4 = N3.frac (48192907691567819266913300) (432788114270522698649660259) := by simp only [q11EdgeS005G005082E2LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (432788114270522698649660259 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (210219474583428746530568070652545396765629647726091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11704382143057712994561 : Int) * (48192907691567819266913300 : Int) * (210219474583428746530568070652545396765629647726091 : Int) = (62674245356357232502288178652012877587795395700 : Int) * 4371597113843663622723841 * 432788114270522698649660259 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH4) = N3.frac (62674245356357232502288178652012877587795395700) (210219474583428746530568070652545396765629647726091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (210219474583428746530568070652545396765629647726091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1471536322084001225713976494567817777359407534082637 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 210219474583428746530568070652545396765629647726091 + (62674245356357232502288178652012877587795395700 : Int) * 7) * (1471536322084001225713976494567817777359407534082637 : Int) = (210658194300923247158084087903109486908744215495991 : Int) * 7 * 210219474583428746530568070652545396765629647726091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH4)) = N3.frac (210658194300923247158084087903109486908744215495991) (1471536322084001225713976494567817777359407534082637) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1471536322084001225713976494567817777359407534082637 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1471536322084001225713976494567817777359407534082637 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (210658194300923247158084087903109486908744215495991 : Int) * 1471536322084001225713976494567817777359407534082637 = (210658194300923247158084087903109486908744215495991 : Int) * 1471536322084001225713976494567817777359407534082637 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH4)) = q11EdgeS005G005082E2LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 3 2 q11EdgeS005G005082E2LogH4 q11EdgeS005G005082E2LogH3 q11EdgeS005G005082E2LogH4_exact hBridge32
theorem q11EdgeS005G005082E2LogH2_exact : hsum (q11EdgeS005G005082E2LogY ^ 2) 2 4 = q11EdgeS005G005082E2LogH2 := by
  have hBridge1 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge8 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogH2 = N3.frac (6445292058576862106967149263459961404658546324224190020407342754311625573472) (32164819692692697831393931963272154274332208349367980781934189438045620243585) := by simp only [q11EdgeS005G005082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E2LogH3 = N3.frac (210658194300923247158084087903109486908744215495991) (1471536322084001225713976494567817777359407534082637) := by simp only [q11EdgeS005G005082E2LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1471536322084001225713976494567817777359407534082637 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6432963938538539566278786392654430854866441669873596156386837887609124048717 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11704382143057712994561 : Int) * (210658194300923247158084087903109486908744215495991 : Int) * (6432963938538539566278786392654430854866441669873596156386837887609124048717 : Int) = (2465624007664508137672574161106109958420930870118772804100973340500304951 : Int) * 4371597113843663622723841 * 1471536322084001225713976494567817777359407534082637 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH3) = N3.frac (2465624007664508137672574161106109958420930870118772804100973340500304951) (6432963938538539566278786392654430854866441669873596156386837887609124048717) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6432963938538539566278786392654430854866441669873596156386837887609124048717 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (32164819692692697831393931963272154274332208349367980781934189438045620243585 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6432963938538539566278786392654430854866441669873596156386837887609124048717 + (2465624007664508137672574161106109958420930870118772804100973340500304951 : Int) * 5) * (32164819692692697831393931963272154274332208349367980781934189438045620243585 : Int) = (6445292058576862106967149263459961404658546324224190020407342754311625573472 : Int) * 5 * 6432963938538539566278786392654430854866441669873596156386837887609124048717 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH3)) = N3.frac (6445292058576862106967149263459961404658546324224190020407342754311625573472) (32164819692692697831393931963272154274332208349367980781934189438045620243585) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (32164819692692697831393931963272154274332208349367980781934189438045620243585 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (32164819692692697831393931963272154274332208349367980781934189438045620243585 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6445292058576862106967149263459961404658546324224190020407342754311625573472 : Int) * 32164819692692697831393931963272154274332208349367980781934189438045620243585 = (6445292058576862106967149263459961404658546324224190020407342754311625573472 : Int) * 32164819692692697831393931963272154274332208349367980781934189438045620243585 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH3)) = q11EdgeS005G005082E2LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 2 3 q11EdgeS005G005082E2LogH3 q11EdgeS005G005082E2LogH2 q11EdgeS005G005082E2LogH3_exact hBridge32
theorem q11EdgeS005G005082E2LogH1_exact : hsum (q11EdgeS005G005082E2LogY ^ 2) 1 5 = q11EdgeS005G005082E2LogH1 := by
  have hBridge1 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge8 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogH1 = N3.frac (140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361) (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955) := by simp only [q11EdgeS005G005082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E2LogH2 = N3.frac (6445292058576862106967149263459961404658546324224190020407342754311625573472) (32164819692692697831393931963272154274332208349367980781934189438045620243585) := by simp only [q11EdgeS005G005082E2LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32164819692692697831393931963272154274332208349367980781934189438045620243585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (140611632935877233342099337372922696698891063776064332110316317204483184823262280963068823167606809985 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11704382143057712994561 : Int) * (6445292058576862106967149263459961404658546324224190020407342754311625573472 : Int) * (140611632935877233342099337372922696698891063776064332110316317204483184823262280963068823167606809985 : Int) = (75438161277198711943280360663036216745802426518176226607566625340837826070831860916516858041885792 : Int) * 4371597113843663622723841 * 32164819692692697831393931963272154274332208349367980781934189438045620243585 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH2) = N3.frac (75438161277198711943280360663036216745802426518176226607566625340837826070831860916516858041885792) (140611632935877233342099337372922696698891063776064332110316317204483184823262280963068823167606809985) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (140611632935877233342099337372922696698891063776064332110316317204483184823262280963068823167606809985 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 140611632935877233342099337372922696698891063776064332110316317204483184823262280963068823167606809985 + (75438161277198711943280360663036216745802426518176226607566625340837826070831860916516858041885792 : Int) * 3) * (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 : Int) = (140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361 : Int) * 3 * 140611632935877233342099337372922696698891063776064332110316317204483184823262280963068823167606809985 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH2)) = N3.frac (140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361) (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361 : Int) * 421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 = (140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361 : Int) * 421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH2)) = q11EdgeS005G005082E2LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 1 4 q11EdgeS005G005082E2LogH2 q11EdgeS005G005082E2LogH1 q11EdgeS005G005082E2LogH2_exact hBridge32
theorem q11EdgeS005G005082E2LogH0_exact : hsum (q11EdgeS005G005082E2LogY ^ 2) 0 6 = q11EdgeS005G005082E2LogH0 := by
  have hBridge1 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge8 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082E2LogH0 = N3.frac (615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892) (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385) := by simp only [q11EdgeS005G005082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082E2LogH1 = N3.frac (140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361) (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955) := by simp only [q11EdgeS005G005082E2LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (11704382143057712994561 : Int) * (140837947419708829477929178454911805349128471055618860790139017080505698301474776545818373741732467361 : Int) * (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) = (549473718948047043231440782862064489437980893547375565400743053081971065954909305544331438553700363678156401910174167674507 : Int) * 4371597113843663622723841 * 421834898807631700026298012118768090096673191328192996330948951613449554469786842889206469502820429955 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH1) = N3.frac (549473718948047043231440782862064489437980893547375565400743053081971065954909305544331438553700363678156401910174167674507) (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 + (549473718948047043231440782862064489437980893547375565400743053081971065954909305544331438553700363678156401910174167674507 : Int) * 1) * (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) = (615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892 : Int) * 1 * 614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH1)) = N3.frac (615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892) (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892 : Int) * 614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 = (615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892 : Int) * 614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082E2LogY ^ 2) * q11EdgeS005G005082E2LogH1)) = q11EdgeS005G005082E2LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 0 5 q11EdgeS005G005082E2LogH1 q11EdgeS005G005082E2LogH0 q11EdgeS005G005082E2LogH1_exact hBridge32
theorem q11EdgeS005G005082E2LogP0_exact : (q11EdgeS005G005082E2LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082E2LogP0 := by
  have hBridge1 : q11EdgeS005G005082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082E2LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082E2LogP1_exact : (q11EdgeS005G005082E2LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082E2LogP1 := by
  have hBridge1 : q11EdgeS005G005082E2LogP1 = N3.frac (11704382143057712994561) (4371597113843663622723841) := by simp only [q11EdgeS005G005082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E2LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E2LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge10 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (11704382143057712994561 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 1 * 4371597113843663622723841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogP0 * (q11EdgeS005G005082E2LogY ^ 2)) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11704382143057712994561 : Int) * 4371597113843663622723841 = (11704382143057712994561 : Int) * 4371597113843663622723841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E2LogP0 * (q11EdgeS005G005082E2LogY ^ 2)) = q11EdgeS005G005082E2LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 0 q11EdgeS005G005082E2LogP0 q11EdgeS005G005082E2LogP1 q11EdgeS005G005082E2LogP0_exact hBridge19
theorem q11EdgeS005G005082E2LogP2_exact : (q11EdgeS005G005082E2LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082E2LogP2 := by
  have hBridge1 : q11EdgeS005G005082E2LogP2 = N3.frac (136992561350728262334920979838187198015582721) (19110861325766249684597097332049581524148149793281) := by simp only [q11EdgeS005G005082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E2LogP1 = N3.frac (11704382143057712994561) (4371597113843663622723841) := by simp only [q11EdgeS005G005082E2LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge10 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge9.trans hBridge8
  have hInt11 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (19110861325766249684597097332049581524148149793281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11704382143057712994561 : Int) * (11704382143057712994561 : Int) * (19110861325766249684597097332049581524148149793281 : Int) = (136992561350728262334920979838187198015582721 : Int) * 4371597113843663622723841 * 4371597113843663622723841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogP1 * (q11EdgeS005G005082E2LogY ^ 2)) = N3.frac (136992561350728262334920979838187198015582721) (19110861325766249684597097332049581524148149793281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (19110861325766249684597097332049581524148149793281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (19110861325766249684597097332049581524148149793281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (136992561350728262334920979838187198015582721 : Int) * 19110861325766249684597097332049581524148149793281 = (136992561350728262334920979838187198015582721 : Int) * 19110861325766249684597097332049581524148149793281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E2LogP1 * (q11EdgeS005G005082E2LogY ^ 2)) = q11EdgeS005G005082E2LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 1 q11EdgeS005G005082E2LogP1 q11EdgeS005G005082E2LogP2 q11EdgeS005G005082E2LogP1_exact hBridge19
theorem q11EdgeS005G005082E2LogP3_exact : (q11EdgeS005G005082E2LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082E2LogP3 := by
  have hBridge1 : q11EdgeS005G005082E2LogP3 = N3.frac (1603413288805202084666400640751665545614557523830924258570318580481) (83544986214786228133490732372135465647616125582773976056971920618300312321) := by simp only [q11EdgeS005G005082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E2LogP2 = N3.frac (136992561350728262334920979838187198015582721) (19110861325766249684597097332049581524148149793281) := by simp only [q11EdgeS005G005082E2LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge10 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge9.trans hBridge8
  have hInt11 : (19110861325766249684597097332049581524148149793281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (83544986214786228133490732372135465647616125582773976056971920618300312321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (136992561350728262334920979838187198015582721 : Int) * (11704382143057712994561 : Int) * (83544986214786228133490732372135465647616125582773976056971920618300312321 : Int) = (1603413288805202084666400640751665545614557523830924258570318580481 : Int) * 19110861325766249684597097332049581524148149793281 * 4371597113843663622723841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogP2 * (q11EdgeS005G005082E2LogY ^ 2)) = N3.frac (1603413288805202084666400640751665545614557523830924258570318580481) (83544986214786228133490732372135465647616125582773976056971920618300312321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (83544986214786228133490732372135465647616125582773976056971920618300312321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (83544986214786228133490732372135465647616125582773976056971920618300312321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1603413288805202084666400640751665545614557523830924258570318580481 : Int) * 83544986214786228133490732372135465647616125582773976056971920618300312321 = (1603413288805202084666400640751665545614557523830924258570318580481 : Int) * 83544986214786228133490732372135465647616125582773976056971920618300312321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E2LogP2 * (q11EdgeS005G005082E2LogY ^ 2)) = q11EdgeS005G005082E2LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 2 q11EdgeS005G005082E2LogP2 q11EdgeS005G005082E2LogP3 q11EdgeS005G005082E2LogP2_exact hBridge19
theorem q11EdgeS005G005082E2LogP4_exact : (q11EdgeS005G005082E2LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082E2LogP4 := by
  have hBridge1 : q11EdgeS005G005082E2LogP4 = N3.frac (18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841) (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961) := by simp only [q11EdgeS005G005082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E2LogP3 = N3.frac (1603413288805202084666400640751665545614557523830924258570318580481) (83544986214786228133490732372135465647616125582773976056971920618300312321) := by simp only [q11EdgeS005G005082E2LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge10 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge9.trans hBridge8
  have hInt11 : (83544986214786228133490732372135465647616125582773976056971920618300312321 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1603413288805202084666400640751665545614557523830924258570318580481 : Int) * (11704382143057712994561 : Int) * (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 : Int) = (18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841 : Int) * 83544986214786228133490732372135465647616125582773976056971920618300312321 * 4371597113843663622723841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogP3 * (q11EdgeS005G005082E2LogY ^ 2)) = N3.frac (18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841) (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841 : Int) * 365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 = (18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841 : Int) * 365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E2LogP3 * (q11EdgeS005G005082E2LogY ^ 2)) = q11EdgeS005G005082E2LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 3 q11EdgeS005G005082E2LogP3 q11EdgeS005G005082E2LogP4 q11EdgeS005G005082E2LogP3_exact hBridge19
theorem q11EdgeS005G005082E2LogP5_exact : (q11EdgeS005G005082E2LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082E2LogP5 := by
  have hBridge1 : q11EdgeS005G005082E2LogP5 = N3.frac (219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801) (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201) := by simp only [q11EdgeS005G005082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E2LogP4 = N3.frac (18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841) (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961) := by simp only [q11EdgeS005G005082E2LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge10 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge9.trans hBridge8
  have hInt11 : (365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (18766961865433046867691643521798410151278526831358710898971227262821396504654337193763841 : Int) * (11704382143057712994561 : Int) * (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 : Int) = (219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801 : Int) * 365225020612668138550907369799799212204911853963803460026795629102553726813668262241737203032744961 * 4371597113843663622723841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogP4 * (q11EdgeS005G005082E2LogY ^ 2)) = N3.frac (219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801) (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801 : Int) * 1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 = (219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801 : Int) * 1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E2LogP4 * (q11EdgeS005G005082E2LogY ^ 2)) = q11EdgeS005G005082E2LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 4 q11EdgeS005G005082E2LogP4 q11EdgeS005G005082E2LogP5 q11EdgeS005G005082E2LogP4_exact hBridge19
theorem q11EdgeS005G005082E2LogP6_exact : (q11EdgeS005G005082E2LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082E2LogP6 := by
  have hBridge1 : q11EdgeS005G005082E2LogP6 = N3.frac (2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361) (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041) := by simp only [q11EdgeS005G005082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082E2LogP5 = N3.frac (219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801) (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201) := by simp only [q11EdgeS005G005082E2LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge10 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge9.trans hBridge8
  have hInt11 : (1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (219655693337219620288358387914643688929613020594300453079632607292113818906913546812177771733140015558751468801 : Int) * (11704382143057712994561 : Int) * (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 : Int) = (2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361 : Int) * 1596616646013832589715703766346376285123286384912439814820003760093094730877707725734144742282485012864973890179933887315201 * 4371597113843663622723841 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082E2LogP5 * (q11EdgeS005G005082E2LogY ^ 2)) = N3.frac (2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361) (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361 : Int) * 6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 = (2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361 : Int) * 6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082E2LogP5 * (q11EdgeS005G005082E2LogY ^ 2)) = q11EdgeS005G005082E2LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2LogY ^ 2) 5 q11EdgeS005G005082E2LogP5 q11EdgeS005G005082E2LogP6 q11EdgeS005G005082E2LogP5_exact hBridge19
def q11EdgeS005G005082E2LogPositive : QI := ⟨((648236938147 : Rat) / 1099511627776), ((648236938149 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082E2LogPositive_exact : logPos q11EdgeS005G005082E2LogArgument q11EdgeS005G005082E2LogK = q11EdgeS005G005082E2LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082E2LogArgument q11EdgeS005G005082E2LogK q11EdgeS005G005082E2LogDown q11EdgeS005G005082E2LogUp q11EdgeS005G005082E2LogY q11EdgeS005G005082E2LogH0 q11EdgeS005G005082E2LogP6 q11EdgeS005G005082E2LogPositive
    q11EdgeS005G005082E2LogDown_exact q11EdgeS005G005082E2LogUp_exact q11EdgeS005G005082E2LogY_exact q11EdgeS005G005082E2LogH0_exact q11EdgeS005G005082E2LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E2LogDown = N3.frac (991324834945) (1099511627776) := by simp only [q11EdgeS005G005082E2LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082E2LogUp = N3.frac (495662417473) (549755813888) := by simp only [q11EdgeS005G005082E2LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082E2LogY = N3.frac (-108186792831) (2090836462721) := by simp only [q11EdgeS005G005082E2LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082E2LogH0 = N3.frac (615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892) (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385) := by simp only [q11EdgeS005G005082E2LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082E2LogP6 = N3.frac (2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361) (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041) := by simp only [q11EdgeS005G005082E2LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (991324834945 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082E2LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2090836462721 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-108186792831 : Int) * 1 < (0 : Int) * 2090836462721 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082E2LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G005082E2LogY) = N3.frac (108186792831) (2090836462721) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-108186792831) (2090836462721))
  have hInt18 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-108186792831 : Int) * (615246882434273594083777390826216934261903239084836704271102190688923442453872383713190057217310430316693104121184720784026892 : Int) * (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 : Int) = (-66561587009835370297115411839237651390456471622639090558442545564092817635176441850491031242298199871687538576564923705744097258736811252 : Int) * 2090836462721 * 614697408715325547040545950043354869772465258191289328705701447635841471387917474407645725778756729953014947719274546616352385 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0) = N3.frac (-66561587009835370297115411839237651390456471622639090558442545564092817635176441850491031242298199871687538576564923705744097258736811252) (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-66561587009835370297115411839237651390456471622639090558442545564092817635176441850491031242298199871687538576564923705744097258736811252 : Int) * (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 : Int) = (-133123174019670740594230823678475302780912943245278181116885091128185635270352883700982062484596399743375077153129847411488194517473622504 : Int) * 1 * 1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) = N3.frac (-133123174019670740594230823678475302780912943245278181116885091128185635270352883700982062484596399743375077153129847411488194517473622504) (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14593546581195229113146798701651075118553893030964543043541535854294741223128797903138140102875441396951659901221450117085344288602014944713061278512162446418561 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (108186792831 : Int) * (2570934174717114388807166066176987113808745981495669202771454888826533239102142710322015726907362594053192668070839699437862874191361 : Int) * (14593546581195229113146798701651075118553893030964543043541535854294741223128797903138140102875441396951659901221450117085344288602014944713061278512162446418561 : Int) = (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991 : Int) * 2090836462721 * 6979764721628820890943702530131534311423853862573372516891822919441576535033384749428130882929742512955714634643854735639828833349328856246144407041 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) = N3.frac (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991) (14593546581195229113146798701651075118553893030964543043541535854294741223128797903138140102875441396951659901221450117085344288602014944713061278512162446418561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2090836462721 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-108186792831 : Int) * (-108186792831 : Int) * (4371597113843663622723841 : Int) = (11704382143057712994561 : Int) * 2090836462721 * 2090836462721 := by decide +kernel
  have hBridge37 : (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) = N3.frac (11704382143057712994561) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G005082E2LogY ^ 2) = (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogY) := pow_two q11EdgeS005G005082E2LogY
  have hBridge39 : (q11EdgeS005G005082E2LogY ^ 2) = N3.frac (11704382143057712994561) (4371597113843663622723841) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4371597113843663622723841 - (11704382143057712994561 : Int) * 1) * (4371597113843663622723841 : Int) = (4359892731700605909729280 : Int) * 1 * 4371597113843663622723841 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2)) = N3.frac (4359892731700605909729280) (4371597113843663622723841) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (14593546581195229113146798701651075118553893030964543043541535854294741223128797903138140102875441396951659901221450117085344288602014944713061278512162446418561 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4371597113843663622723841 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (14554474260127965547918220716577984022117675840726370052989198123089475195782183329175889350955445429460532113382143959466254456829319996191409282604912743546880 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4359892731700605909729280 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991 : Int) * 4371597113843663622723841 * (14554474260127965547918220716577984022117675840726370052989198123089475195782183329175889350955445429460532113382143959466254456829319996191409282604912743546880 : Int) = (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991 : Int) * 14593546581195229113146798701651075118553893030964543043541535854294741223128797903138140102875441396951659901221450117085344288602014944713061278512162446418561 * (4359892731700605909729280 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))) = N3.frac (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991) (14554474260127965547918220716577984022117675840726370052989198123089475195782183329175889350955445429460532113382143959466254456829319996191409282604912743546880) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (14554474260127965547918220716577984022117675840726370052989198123089475195782183329175889350955445429460532113382143959466254456829319996191409282604912743546880 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991 : Int) * (7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 : Int) = (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991 : Int) * 1 * 14554474260127965547918220716577984022117675840726370052989198123089475195782183329175889350955445429460532113382143959466254456829319996191409282604912743546880 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2)))) = N3.frac (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991) (7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G005082E2LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082E2LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G005082E2LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G005082E2LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((495662417473 : Int) * 1099511627776 - (991324834945 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G005082E2LogUp - q11EdgeS005G005082E2LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (991324834945 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (991324834945 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (991324834945 : Int) = (1 : Int) * 1099511627776 * (991324834945 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082E2LogUp - q11EdgeS005G005082E2LogDown) / q11EdgeS005G005082E2LogDown) = N3.frac (1) (991324834945) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-133123174019670740594230823678475302780912943245278181116885091128185635270352883700982062484596399743375077153129847411488194517473622504 : Int) * 7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 - (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991 : Int) * 1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585) * (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 : Int) = (-58040275882927760953893892567469447508491051060127871845393055056253467111274829464257327541679484016474469579864227509240977690126272429903215679542259039412019 : Int) * 1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 * 7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) = N3.frac (-58040275882927760953893892567469447508491051060127871845393055056253467111274829464257327541679484016474469579864227509240977690126272429903215679542259039412019) (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G005082E2LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-58040275882927760953893892567469447508491051060127871845393055056253467111274829464257327541679484016474469579864227509240977690126272429903215679542259039412019 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880) * (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 : Int) = (31505856212402540215038189351295488328441797101046050265496375206834663777658400034458196676105870674992833141713546399646568246343396317974341340281090523173279082517595055421 : Int) * 560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) + ((q11EdgeS005G005082E2LogK : Rat) * L2.lo)) = N3.frac (31505856212402540215038189351295488328441797101046050265496375206834663777658400034458196676105870674992833141713546399646568246343396317974341340281090523173279082517595055421) (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (112069451802985334718970299517650476970306103973593049408016825547788959007522811634654348002356929806846097273042508487890159317585763970673851476057828125310976 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-133123174019670740594230823678475302780912943245278181116885091128185635270352883700982062484596399743375077153129847411488194517473622504 : Int) * 7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 + (278141122942258412412010060409702941061383420855975723563942321097938288234678901849804760745250709291431507774708082995294377927526989156932991 : Int) * 1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585) * (112069451802985334718970299517650476970306103973593049408016825547788959007522811634654348002356929806846097273042508487890159317585763970673851476057828125310976 : Int) = (-11608055176585543624032191891934787211788349593174989678469248647198407652831476076352187880225719829308262962250999325757756077016298230913802968077185774346281 : Int) * 1285231755682116063636219384153310472506790866560539350405303460000011790175029302609146034084590484300134801818606739559585240109051939585 * 7277237130063982773959110358288992011058837920363185026494599061544737597891091664587944675477722714730266056691071979733127228414659998095704641302456371773440 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) = N3.frac (-11608055176585543624032191891934787211788349593174989678469248647198407652831476076352187880225719829308262962250999325757756077016298230913802968077185774346281) (112069451802985334718970299517650476970306103973593049408016825547788959007522811634654348002356929806846097273042508487890159317585763970673851476057828125310976) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (112069451802985334718970299517650476970306103973593049408016825547788959007522811634654348002356929806846097273042508487890159317585763970673851476057828125310976 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (991324834945 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-11608055176585543624032191891934787211788349593174989678469248647198407652831476076352187880225719829308262962250999325757756077016298230913802968077185774346281 : Int) * 991324834945 + (1 : Int) * 112069451802985334718970299517650476970306103973593049408016825547788959007522811634654348002356929806846097273042508487890159317585763970673851476057828125310976) * (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 : Int) = (-58040275882362467216257179551537609188309327703008928663983847944946983523098237234403124108144487050604657666666516073555259000562465690290723839647835527766221 : Int) * 112069451802985334718970299517650476970306103973593049408016825547788959007522811634654348002356929806846097273042508487890159317585763970673851476057828125310976 * 991324834945 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) + ((q11EdgeS005G005082E2LogUp - q11EdgeS005G005082E2LogDown) / q11EdgeS005G005082E2LogDown)) = N3.frac (-58040275882362467216257179551537609188309327703008928663983847944946983523098237234403124108144487050604657666666516073555259000562465690290723839647835527766221) (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G005082E2LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-58040275882362467216257179551537609188309327703008928663983847944946983523098237234403124108144487050604657666666516073555259000562465690290723839647835527766221 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880) * (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 : Int) = (31505856212456450826972570862501806706296771357056792030162049190520581520885088072100975857450151969247430200315831411388201582976031366082627495646305093361722004859923045059 : Int) * 560347259014926673594851497588252384851530519867965247040084127738944795037614058173271740011784649034230486365212542439450796587928819853369257380289140626554880 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) + ((q11EdgeS005G005082E2LogUp - q11EdgeS005G005082E2LogDown) / q11EdgeS005G005082E2LogDown)) + ((q11EdgeS005G005082E2LogK : Rat) * L2.hi)) = N3.frac (31505856212456450826972570862501806706296771357056792030162049190520581520885088072100975857450151969247430200315831411388201582976031366082627495646305093361722004859923045059) (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (648236938147 : Int) * 53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 ≤ (31505856212402540215038189351295488328441797101046050265496375206834663777658400034458196676105870674992833141713546399646568246343396317974341340281090523173279082517595055421 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (31505856212402540215038189351295488328441797101046050265496375206834663777658400034458196676105870674992833141713546399646568246343396317974341340281090523173279082517595055421 : Int) * 1099511627776 < ((648236938147 : Int)+1) * 53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) + ((q11EdgeS005G005082E2LogK : Rat) * L2.lo))) = N3.frac (648236938147) 1099511627776 := root129_rdn_cert (648236938147 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((648236938149 : Int)-1) * 53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 < (31505856212456450826972570862501806706296771357056792030162049190520581520885088072100975857450151969247430200315831411388201582976031366082627495646305093361722004859923045059 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (31505856212456450826972570862501806706296771357056792030162049190520581520885088072100975857450151969247430200315831411388201582976031366082627495646305093361722004859923045059 : Int) * 1099511627776 ≤ (648236938149 : Int) * 53438878919117610320553922423196066365387966143414044097908413671392898086320310418440984727076020148680733334084753269143180521767503724419522989300645888000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) + ((q11EdgeS005G005082E2LogUp - q11EdgeS005G005082E2LogDown) / q11EdgeS005G005082E2LogDown)) + ((q11EdgeS005G005082E2LogK : Rat) * L2.hi))) = N3.frac (648236938149) 1099511627776 := root129_rup_cert (648236938149 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G005082E2LogPositive.lo = N3.frac (648236938147) (1099511627776) := by simp only [q11EdgeS005G005082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G005082E2LogPositive.hi = N3.frac (648236938149) (1099511627776) := by simp only [q11EdgeS005G005082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (648236938147 : Int) * 1099511627776 = (648236938147 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) - ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) + ((q11EdgeS005G005082E2LogK : Rat) * L2.lo))) = q11EdgeS005G005082E2LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (648236938149 : Int) * 1099511627776 = (648236938149 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G005082E2LogY * q11EdgeS005G005082E2LogH0)) + ((2 : Rat) * (((-q11EdgeS005G005082E2LogY) * q11EdgeS005G005082E2LogP6) / ((1 : Rat) - (q11EdgeS005G005082E2LogY ^ 2))))) + ((q11EdgeS005G005082E2LogUp - q11EdgeS005G005082E2LogDown) / q11EdgeS005G005082E2LogDown)) + ((q11EdgeS005G005082E2LogK : Rat) * L2.hi))) = q11EdgeS005G005082E2LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G005082E2LogValue : QI := ⟨((648236938147 : Rat) / 1099511627776), ((648236938149 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082E2LogValue_exact : logI q11EdgeS005G005082E2LogArgument = q11EdgeS005G005082E2LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082E2LogArgument q11EdgeS005G005082E2LogK q11EdgeS005G005082E2LogPositive q11EdgeS005G005082E2LogValue q11EdgeS005G005082E2LogK_exact q11EdgeS005G005082E2LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E2LogArgument = N3.frac (229014278676528308099057163246920394901201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082E2LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (229014278676528308099057163246920394901201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082E2LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082E2LogPositive.lo = N3.frac (648236938147) (1099511627776) := by simp only [q11EdgeS005G005082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082E2LogPositive.hi = N3.frac (648236938149) (1099511627776) := by simp only [q11EdgeS005G005082E2LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082E2LogValue.lo = N3.frac (648236938147) (1099511627776) := by simp only [q11EdgeS005G005082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082E2LogValue.hi = N3.frac (648236938149) (1099511627776) := by simp only [q11EdgeS005G005082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (648236938147 : Int) * 1099511627776 = (648236938147 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082E2LogPositive.lo = q11EdgeS005G005082E2LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (648236938149 : Int) * 1099511627776 = (648236938149 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082E2LogPositive.hi = q11EdgeS005G005082E2LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082E2AtanMagnitude : Rat := ((254959240577414729399 : Rat) / 404981560470000000000)
def q11EdgeS005G005082E2AtanReduced : Rat := ((254959240577414729399 : Rat) / 404981560470000000000)
def q11EdgeS005G005082E2AtanRatio : Rat := ((-195107719100341082404 : Rat) / 2384803963612244188197)
def q11EdgeS005G005082E2AtanDown : Rat := ((-22488557665 : Rat) / 274877906944)
def q11EdgeS005G005082E2AtanUp : Rat := ((-89954230659 : Rat) / 1099511627776)
def q11EdgeS005G005082E2AtanIndex : Nat := 3
theorem q11EdgeS005G005082E2AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082E2AtanArgument = q11EdgeS005G005082E2AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082E2AtanArgument = N3.frac (-254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-254959240577414729399 : Int) * 1 < (0 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082E2AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G005082E2AtanArgument) = N3.frac (254959240577414729399) (404981560470000000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-254959240577414729399) (404981560470000000000))
  have hBridge8 : q11EdgeS005G005082E2AtanMagnitude = N3.frac (254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (254959240577414729399 : Int) * 404981560470000000000 = (254959240577414729399 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G005082E2AtanArgument) = q11EdgeS005G005082E2AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G005082E2AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082E2AtanMagnitude = q11EdgeS005G005082E2AtanReduced := by
  have hBridge1 : q11EdgeS005G005082E2AtanMagnitude = N3.frac (254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (254959240577414729399 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082E2AtanReduced = N3.frac (254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (254959240577414729399 : Int) * 404981560470000000000 = (254959240577414729399 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082E2AtanMagnitude = q11EdgeS005G005082E2AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082E2AtanIndex_exact : atIdx q11EdgeS005G005082E2AtanReduced = q11EdgeS005G005082E2AtanIndex := by
  have hBridge1 : q11EdgeS005G005082E2AtanReduced = N3.frac (254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 404981560470000000000 ≤ (254959240577414729399 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082E2AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 404981560470000000000 ≤ (254959240577414729399 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082E2AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 404981560470000000000 ≤ (254959240577414729399 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082E2AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G005082E2AtanIndex]
theorem q11EdgeS005G005082E2AtanRatio_exact : (q11EdgeS005G005082E2AtanReduced - (q11EdgeS005G005082E2AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082E2AtanReduced * ((q11EdgeS005G005082E2AtanIndex : Rat) / 4)) = q11EdgeS005G005082E2AtanRatio := by
  have hBridge1 : q11EdgeS005G005082E2AtanReduced = N3.frac (254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G005082E2AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082E2AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082E2AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((254959240577414729399 : Int) * 4 - (3 : Int) * 404981560470000000000) * (404981560470000000000 : Int) = (-48776929775085270601 : Int) * 404981560470000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082E2AtanReduced - ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (-48776929775085270601) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (254959240577414729399 : Int) * (3 : Int) * (539975413960000000000 : Int) = (254959240577414729399 : Int) * 404981560470000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082E2AtanReduced * ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat))) = N3.frac (254959240577414729399) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 539975413960000000000 + (254959240577414729399 : Int) * 1) * (539975413960000000000 : Int) = (794934654537414729399 : Int) * 1 * 539975413960000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082E2AtanReduced * ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat)))) = N3.frac (794934654537414729399) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2384803963612244188197 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (794934654537414729399 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-48776929775085270601 : Int) * 539975413960000000000 * (2384803963612244188197 : Int) = (-195107719100341082404 : Int) * 404981560470000000000 * (794934654537414729399 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082E2AtanReduced - ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082E2AtanReduced * ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-195107719100341082404) (2384803963612244188197) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082E2AtanRatio = N3.frac (-195107719100341082404) (2384803963612244188197) := by simp only [q11EdgeS005G005082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2384803963612244188197 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2384803963612244188197 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-195107719100341082404 : Int) * 2384803963612244188197 = (-195107719100341082404 : Int) * 2384803963612244188197 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082E2AtanReduced - ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082E2AtanReduced * ((q11EdgeS005G005082E2AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082E2AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082E2AtanDown_exact : rdn q11EdgeS005G005082E2AtanRatio = q11EdgeS005G005082E2AtanDown := by
  have hBridge1 : q11EdgeS005G005082E2AtanRatio = N3.frac (-195107719100341082404) (2384803963612244188197) := by simp only [q11EdgeS005G005082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2384803963612244188197 : Nat) := by decide +kernel
  have hInt3 : (-89954230660 : Int) * 2384803963612244188197 ≤ (-195107719100341082404 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-195107719100341082404 : Int) * 1099511627776 < ((-89954230660 : Int)+1) * 2384803963612244188197 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082E2AtanRatio) = N3.frac (-89954230660) 1099511627776 := root129_rdn_cert (-89954230660 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-89954230660 : Int) * 274877906944 = (-22488557665 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082E2AtanRatio) = q11EdgeS005G005082E2AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082E2AtanUp_exact : rup q11EdgeS005G005082E2AtanRatio = q11EdgeS005G005082E2AtanUp := by
  have hBridge1 : q11EdgeS005G005082E2AtanRatio = N3.frac (-195107719100341082404) (2384803963612244188197) := by simp only [q11EdgeS005G005082E2AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2384803963612244188197 : Nat) := by decide +kernel
  have hInt3 : ((-89954230659 : Int)-1) * 2384803963612244188197 < (-195107719100341082404 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-195107719100341082404 : Int) * 1099511627776 ≤ (-89954230659 : Int) * 2384803963612244188197 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082E2AtanRatio) = N3.frac (-89954230659) 1099511627776 := root129_rup_cert (-89954230659 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082E2AtanUp = N3.frac (-89954230659) (1099511627776) := by simp only [q11EdgeS005G005082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-89954230659 : Int) * 1099511627776 = (-89954230659 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082E2AtanRatio) = q11EdgeS005G005082E2AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082E2AtanH0 : Rat := ((243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999 : Rat) / (99 * 2 ^ 380))
def q11EdgeS005G005082E2AtanH1 : Rat := ((1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073 : Rat) / (99 * 2 ^ 304))
def q11EdgeS005G005082E2AtanH2 : Rat := ((42501443636819976114305779446590123081870751286330222330391579813904019 : Rat) / (495 * 2 ^ 228))
def q11EdgeS005G005082E2AtanH3 : Rat := ((562263854660759362217401191598703045999655577279 : Rat) / (693 * 2 ^ 152))
def q11EdgeS005G005082E2AtanH4 : Rat := ((826584883952389285340471 : Rat) / (99 * 2 ^ 76))
def q11EdgeS005G005082E2AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082E2AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082E2AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082E2AtanP1 : Rat := ((505735225852030252225 : Rat) / (1 * 2 ^ 76))
def q11EdgeS005G005082E2AtanP2 : Rat := ((255768118667604048357589801956597117450625 : Rat) / (1 * 2 ^ 152))
def q11EdgeS005G005082E2AtanP3 : Rat := ((129350947260109608266508967208773419382410501249788967733890625 : Rat) / (1 * 2 ^ 228))
def q11EdgeS005G005082E2AtanP4 : Rat := ((65417330526765586480898634708306227576498206641195727907763287266094840899312890625 : Rat) / (1 * 2 ^ 304))
def q11EdgeS005G005082E2AtanP5 : Rat := ((33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625 : Rat) / (1 * 2 ^ 380))
def q11EdgeS005G005082E2AtanP6 : Rat := ((16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625 : Rat) / (1 * 2 ^ 456))
theorem q11EdgeS005G005082E2AtanH6_exact : hsum (-q11EdgeS005G005082E2AtanDown ^ 2) 6 0 = q11EdgeS005G005082E2AtanH6 := by
  have hBridge1 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge8 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (-505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082E2AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082E2AtanH5_exact : hsum (-q11EdgeS005G005082E2AtanDown ^ 2) 5 1 = q11EdgeS005G005082E2AtanH5 := by
  have hBridge1 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge8 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (-505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E2AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082E2AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-505735225852030252225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH6)) = q11EdgeS005G005082E2AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E2AtanDown ^ 2) 5 0 q11EdgeS005G005082E2AtanH6 q11EdgeS005G005082E2AtanH5 q11EdgeS005G005082E2AtanH6_exact hBridge33
private theorem root158SharedFracBridge_663303b770e44649 : q11EdgeS005G005082E2AtanH4 = N3.frac (826584883952389285340471) (((99 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanH4_exact : hsum (-q11EdgeS005G005082E2AtanDown ^ 2) 4 2 = q11EdgeS005G005082E2AtanH4 := by
  have hBridge1 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge8 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (-505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E2AtanH4 = N3.frac (826584883952389285340471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_663303b770e44649
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E2AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082E2AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-505735225852030252225 : Int) * (1 : Int) * (((11 * 2 ^ 76 : Nat) : Int) : Int) = (-505735225852030252225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH5) = N3.frac (-505735225852030252225) (((11 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 76 : Nat) : Int) + (-505735225852030252225 : Int) * 9) * (((99 * 2 ^ 76 : Nat) : Int) : Int) = (826584883952389285340471 : Int) * 9 * ((11 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH5)) = N3.frac (826584883952389285340471) (((99 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (826584883952389285340471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) = (826584883952389285340471 : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH5)) = q11EdgeS005G005082E2AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E2AtanDown ^ 2) 4 1 q11EdgeS005G005082E2AtanH5 q11EdgeS005G005082E2AtanH4 q11EdgeS005G005082E2AtanH5_exact hBridge33
private theorem root158SharedFracBridge_aed7f9dc676becd1 : q11EdgeS005G005082E2AtanH3 = N3.frac (562263854660759362217401191598703045999655577279) (((693 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanH3_exact : hsum (-q11EdgeS005G005082E2AtanDown ^ 2) 3 3 = q11EdgeS005G005082E2AtanH3 := by
  have hBridge1 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge8 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (-505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E2AtanH3 = N3.frac (562263854660759362217401191598703045999655577279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aed7f9dc676becd1
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E2AtanH4 = N3.frac (826584883952389285340471) (((99 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_663303b770e44649
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-505735225852030252225 : Int) * (826584883952389285340471 : Int) * (((99 * 2 ^ 152 : Nat) : Int) : Int) = (-418033092971535811668578900471004001130297975 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH4) = N3.frac (-418033092971535811668578900471004001130297975) (((99 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 152 : Nat) : Int) + (-418033092971535811668578900471004001130297975 : Int) * 7) * (((693 * 2 ^ 152 : Nat) : Int) : Int) = (562263854660759362217401191598703045999655577279 : Int) * 7 * ((99 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH4)) = N3.frac (562263854660759362217401191598703045999655577279) (((693 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (562263854660759362217401191598703045999655577279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) = (562263854660759362217401191598703045999655577279 : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH4)) = q11EdgeS005G005082E2AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E2AtanDown ^ 2) 3 2 q11EdgeS005G005082E2AtanH4 q11EdgeS005G005082E2AtanH3 q11EdgeS005G005082E2AtanH4_exact hBridge33
private theorem root158SharedFracBridge_6f82e0a33d123ace : q11EdgeS005G005082E2AtanH2 = N3.frac (42501443636819976114305779446590123081870751286330222330391579813904019) (((495 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanH2_exact : hsum (-q11EdgeS005G005082E2AtanDown ^ 2) 2 4 = q11EdgeS005G005082E2AtanH2 := by
  have hBridge1 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge8 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (-505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E2AtanH2 = N3.frac (42501443636819976114305779446590123081870751286330222330391579813904019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6f82e0a33d123ace
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E2AtanH3 = N3.frac (562263854660759362217401191598703045999655577279) (((693 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_aed7f9dc676becd1
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-505735225852030252225 : Int) * (562263854660759362217401191598703045999655577279 : Int) * (((99 * 2 ^ 228 : Nat) : Int) : Int) = (-40622376789327464089354490249794381034097095794808895935307764170825 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((693 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH3) = N3.frac (-40622376789327464089354490249794381034097095794808895935307764170825) (((99 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 228 : Nat) : Int) + (-40622376789327464089354490249794381034097095794808895935307764170825 : Int) * 5) * (((495 * 2 ^ 228 : Nat) : Int) : Int) = (42501443636819976114305779446590123081870751286330222330391579813904019 : Int) * 5 * ((99 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH3)) = N3.frac (42501443636819976114305779446590123081870751286330222330391579813904019) (((495 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (42501443636819976114305779446590123081870751286330222330391579813904019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) = (42501443636819976114305779446590123081870751286330222330391579813904019 : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH3)) = q11EdgeS005G005082E2AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E2AtanDown ^ 2) 2 3 q11EdgeS005G005082E2AtanH3 q11EdgeS005G005082E2AtanH2 q11EdgeS005G005082E2AtanH3_exact hBridge33
private theorem root158SharedFracBridge_7594c9d24ba56ae6 : q11EdgeS005G005082E2AtanH1 = N3.frac (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073) (((99 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanH1_exact : hsum (-q11EdgeS005G005082E2AtanDown ^ 2) 1 5 = q11EdgeS005G005082E2AtanH1 := by
  have hBridge1 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge8 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (-505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E2AtanH1 = N3.frac (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7594c9d24ba56ae6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E2AtanH2 = N3.frac (42501443636819976114305779446590123081870751286330222330391579813904019) (((495 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_6f82e0a33d123ace
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-505735225852030252225 : Int) * (42501443636819976114305779446590123081870751286330222330391579813904019 : Int) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (-4298895439340896929293880926562412014448200261670276991580558496418814441845226974102238455 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((495 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH2) = N3.frac (-4298895439340896929293880926562412014448200261670276991580558496418814441845226974102238455) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 304 : Nat) : Int) + (-4298895439340896929293880926562412014448200261670276991580558496418814441845226974102238455 : Int) * 3) * (((99 * 2 ^ 304 : Nat) : Int) : Int) = (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073 : Int) * 3 * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH2)) = N3.frac (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073) (((99 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073 : Int) * ((99 * 2 ^ 304 : Nat) : Int) = (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073 : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH2)) = q11EdgeS005G005082E2AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E2AtanDown ^ 2) 1 4 q11EdgeS005G005082E2AtanH2 q11EdgeS005G005082E2AtanH1 q11EdgeS005G005082E2AtanH2_exact hBridge33
private theorem root158SharedFracBridge_444805e7f6627a7d : q11EdgeS005G005082E2AtanH0 = N3.frac (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999) (((99 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanH0_exact : hsum (-q11EdgeS005G005082E2AtanDown ^ 2) 0 6 = q11EdgeS005G005082E2AtanH0 := by
  have hBridge1 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge6 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge8 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (-505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082E2AtanH0 = N3.frac (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_444805e7f6627a7d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082E2AtanH1 = N3.frac (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073) (((99 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_7594c9d24ba56ae6
  have hInt20 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-505735225852030252225 : Int) * (1071256100065267756620445442553589257020727111593944063344301598762694511833196553890731576073 : Int) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (-541771945711873308715866141125542081467746658183983882457128503591897698758476174489015465979404101276249965012425 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((99 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH1) = N3.frac (-541771945711873308715866141125542081467746658183983882457128503591897698758476174489015465979404101276249965012425) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 380 : Nat) : Int) + (-541771945711873308715866141125542081467746658183983882457128503591897698758476174489015465979404101276249965012425 : Int) * 1) * (((99 * 2 ^ 380 : Nat) : Int) : Int) = (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999 : Int) * 1 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH1)) = N3.frac (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999) (((99 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) = (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999 : Int) * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082E2AtanDown ^ 2)) * q11EdgeS005G005082E2AtanH1)) = q11EdgeS005G005082E2AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082E2AtanDown ^ 2) 0 5 q11EdgeS005G005082E2AtanH1 q11EdgeS005G005082E2AtanH0 q11EdgeS005G005082E2AtanH1_exact hBridge33
theorem q11EdgeS005G005082E2AtanP0_exact : (q11EdgeS005G005082E2AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082E2AtanP0 := by
  have hBridge1 : q11EdgeS005G005082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082E2AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_84b40e8295b6ac47 : q11EdgeS005G005082E2AtanP1 = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanP1_exact : (q11EdgeS005G005082E2AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082E2AtanP1 := by
  have hBridge1 : q11EdgeS005G005082E2AtanP1 = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_84b40e8295b6ac47
  have hBridge2 : q11EdgeS005G005082E2AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082E2AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge10 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (505735225852030252225 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 1 * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E2AtanP0 * (q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (505735225852030252225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) = (505735225852030252225 : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E2AtanP0 * (q11EdgeS005G005082E2AtanDown ^ 2)) = q11EdgeS005G005082E2AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2AtanDown ^ 2) 0 q11EdgeS005G005082E2AtanP0 q11EdgeS005G005082E2AtanP1 q11EdgeS005G005082E2AtanP0_exact hBridge19
private theorem root158SharedFracBridge_a590d387eb6fa6e1 : q11EdgeS005G005082E2AtanP2 = N3.frac (255768118667604048357589801956597117450625) (((1 * 2 ^ 152 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanP2_exact : (q11EdgeS005G005082E2AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082E2AtanP2 := by
  have hBridge1 : q11EdgeS005G005082E2AtanP2 = N3.frac (255768118667604048357589801956597117450625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a590d387eb6fa6e1
  have hBridge2 : q11EdgeS005G005082E2AtanP1 = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := root158SharedFracBridge_84b40e8295b6ac47
  have hBridge3 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge10 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (505735225852030252225 : Int) * (505735225852030252225 : Int) * (((1 * 2 ^ 152 : Nat) : Int) : Int) = (255768118667604048357589801956597117450625 : Int) * ((1 * 2 ^ 76 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E2AtanP1 * (q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (255768118667604048357589801956597117450625) (((1 * 2 ^ 152 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (255768118667604048357589801956597117450625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) = (255768118667604048357589801956597117450625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E2AtanP1 * (q11EdgeS005G005082E2AtanDown ^ 2)) = q11EdgeS005G005082E2AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2AtanDown ^ 2) 1 q11EdgeS005G005082E2AtanP1 q11EdgeS005G005082E2AtanP2 q11EdgeS005G005082E2AtanP1_exact hBridge19
private theorem root158SharedFracBridge_38329e51d998a673 : q11EdgeS005G005082E2AtanP3 = N3.frac (129350947260109608266508967208773419382410501249788967733890625) (((1 * 2 ^ 228 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanP3_exact : (q11EdgeS005G005082E2AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082E2AtanP3 := by
  have hBridge1 : q11EdgeS005G005082E2AtanP3 = N3.frac (129350947260109608266508967208773419382410501249788967733890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_38329e51d998a673
  have hBridge2 : q11EdgeS005G005082E2AtanP2 = N3.frac (255768118667604048357589801956597117450625) (((1 * 2 ^ 152 : Nat) : Int)) := root158SharedFracBridge_a590d387eb6fa6e1
  have hBridge3 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge10 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 152 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 152 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (255768118667604048357589801956597117450625 : Int) * (505735225852030252225 : Int) * (((1 * 2 ^ 228 : Nat) : Int) : Int) = (129350947260109608266508967208773419382410501249788967733890625 : Int) * ((1 * 2 ^ 152 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E2AtanP2 * (q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (129350947260109608266508967208773419382410501249788967733890625) (((1 * 2 ^ 228 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (129350947260109608266508967208773419382410501249788967733890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) = (129350947260109608266508967208773419382410501249788967733890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E2AtanP2 * (q11EdgeS005G005082E2AtanDown ^ 2)) = q11EdgeS005G005082E2AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2AtanDown ^ 2) 2 q11EdgeS005G005082E2AtanP2 q11EdgeS005G005082E2AtanP3 q11EdgeS005G005082E2AtanP2_exact hBridge19
private theorem root158SharedFracBridge_80c8a9e22e40a5a9 : q11EdgeS005G005082E2AtanP4 = N3.frac (65417330526765586480898634708306227576498206641195727907763287266094840899312890625) (((1 * 2 ^ 304 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanP4_exact : (q11EdgeS005G005082E2AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082E2AtanP4 := by
  have hBridge1 : q11EdgeS005G005082E2AtanP4 = N3.frac (65417330526765586480898634708306227576498206641195727907763287266094840899312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_80c8a9e22e40a5a9
  have hBridge2 : q11EdgeS005G005082E2AtanP3 = N3.frac (129350947260109608266508967208773419382410501249788967733890625) (((1 * 2 ^ 228 : Nat) : Int)) := root158SharedFracBridge_38329e51d998a673
  have hBridge3 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge10 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 228 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 228 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (129350947260109608266508967208773419382410501249788967733890625 : Int) * (505735225852030252225 : Int) * (((1 * 2 ^ 304 : Nat) : Int) : Int) = (65417330526765586480898634708306227576498206641195727907763287266094840899312890625 : Int) * ((1 * 2 ^ 228 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E2AtanP3 * (q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (65417330526765586480898634708306227576498206641195727907763287266094840899312890625) (((1 * 2 ^ 304 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (65417330526765586480898634708306227576498206641195727907763287266094840899312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) = (65417330526765586480898634708306227576498206641195727907763287266094840899312890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E2AtanP3 * (q11EdgeS005G005082E2AtanDown ^ 2)) = q11EdgeS005G005082E2AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2AtanDown ^ 2) 3 q11EdgeS005G005082E2AtanP3 q11EdgeS005G005082E2AtanP4 q11EdgeS005G005082E2AtanP3_exact hBridge19
private theorem root158SharedFracBridge_3785644bc8dd7181 : q11EdgeS005G005082E2AtanP5 = N3.frac (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625) (((1 * 2 ^ 380 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanP5_exact : (q11EdgeS005G005082E2AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082E2AtanP5 := by
  have hBridge1 : q11EdgeS005G005082E2AtanP5 = N3.frac (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3785644bc8dd7181
  have hBridge2 : q11EdgeS005G005082E2AtanP4 = N3.frac (65417330526765586480898634708306227576498206641195727907763287266094840899312890625) (((1 * 2 ^ 304 : Nat) : Int)) := root158SharedFracBridge_80c8a9e22e40a5a9
  have hBridge3 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge10 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 304 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 304 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (65417330526765586480898634708306227576498206641195727907763287266094840899312890625 : Int) * (505735225852030252225 : Int) * (((1 * 2 ^ 380 : Nat) : Int) : Int) = (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625 : Int) * ((1 * 2 ^ 304 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E2AtanP4 * (q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625) (((1 * 2 ^ 380 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) = (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E2AtanP4 * (q11EdgeS005G005082E2AtanDown ^ 2)) = q11EdgeS005G005082E2AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2AtanDown ^ 2) 4 q11EdgeS005G005082E2AtanP4 q11EdgeS005G005082E2AtanP5 q11EdgeS005G005082E2AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f4367007120a9912 : q11EdgeS005G005082E2AtanP6 = N3.frac (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625) (((1 * 2 ^ 456 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanP6_exact : (q11EdgeS005G005082E2AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082E2AtanP6 := by
  have hBridge1 : q11EdgeS005G005082E2AtanP6 = N3.frac (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f4367007120a9912
  have hBridge2 : q11EdgeS005G005082E2AtanP5 = N3.frac (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625) (((1 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_3785644bc8dd7181
  have hBridge3 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22488557665 : Int) * (-22488557665 : Int) * (((1 * 2 ^ 76 : Nat) : Int) : Int) = (505735225852030252225 : Int) * 274877906944 * 274877906944 := rfl
  have hBridge8 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082E2AtanDown ^ 2) = (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanDown) := pow_two q11EdgeS005G005082E2AtanDown
  have hBridge10 : (q11EdgeS005G005082E2AtanDown ^ 2) = N3.frac (505735225852030252225) (((1 * 2 ^ 76 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 76 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 76 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (33083848428590707029780503989168173247477819632323633209229611457102134418479125067847573653412587890625 : Int) * (505735225852030252225 : Int) * (((1 * 2 ^ 456 : Nat) : Int) : Int) = (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625 : Int) * ((1 * 2 ^ 380 : Nat) : Int) * ((1 * 2 ^ 76 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082E2AtanP5 * (q11EdgeS005G005082E2AtanDown ^ 2)) = N3.frac (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625) (((1 * 2 ^ 456 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) = (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625 : Int) * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082E2AtanP5 * (q11EdgeS005G005082E2AtanDown ^ 2)) = q11EdgeS005G005082E2AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082E2AtanDown ^ 2) 5 q11EdgeS005G005082E2AtanP5 q11EdgeS005G005082E2AtanP6 q11EdgeS005G005082E2AtanP5_exact hBridge19
def q11EdgeS005G005082E2AtanSeries : QI := ⟨((-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155 : Rat) / (1287 * 2 ^ 494)), ((-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997 : Rat) / (1287 * 2 ^ 494))⟩
def q11EdgeS005G005082E2AtanShifted : QI := ⟨((17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Rat) / (613689422607421875 * 2 ^ 494)), ((17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS005G005082E2AtanPositive : QI := ⟨((17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Rat) / (613689422607421875 * 2 ^ 494)), ((17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Rat) / (613689422607421875 * 2 ^ 494))⟩
def q11EdgeS005G005082E2AtanValue : QI := ⟨((-154445654289 : Rat) / 274877906944), ((-308891308577 : Rat) / 549755813888)⟩
private theorem root158SharedFracBridge_55fea978b44bb205 : q11EdgeS005G005082E2AtanSeries.lo = N3.frac (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_261fd846122e01eb : q11EdgeS005G005082E2AtanSeries.hi = N3.frac (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997) (((1287 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanSeries_exact : atser q11EdgeS005G005082E2AtanRatio = q11EdgeS005G005082E2AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082E2AtanRatio q11EdgeS005G005082E2AtanDown q11EdgeS005G005082E2AtanUp q11EdgeS005G005082E2AtanH0 q11EdgeS005G005082E2AtanP6 q11EdgeS005G005082E2AtanSeries
    q11EdgeS005G005082E2AtanDown_exact q11EdgeS005G005082E2AtanUp_exact q11EdgeS005G005082E2AtanH0_exact q11EdgeS005G005082E2AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E2AtanDown = N3.frac (-22488557665) (274877906944) := by simp only [q11EdgeS005G005082E2AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082E2AtanUp = N3.frac (-89954230659) (1099511627776) := by simp only [q11EdgeS005G005082E2AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082E2AtanH0 = N3.frac (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999) (((99 * 2 ^ 380 : Nat) : Int)) := root158SharedFracBridge_444805e7f6627a7d
  have hBridge7 : q11EdgeS005G005082E2AtanP6 = N3.frac (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625) (((1 * 2 ^ 456 : Nat) : Int)) := root158SharedFracBridge_f4367007120a9912
  have hInt8 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-22488557665 : Int) * 1 < (0 : Int) * 274877906944 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082E2AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((99 * 2 ^ 380 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 380 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt14 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt15 : (-22488557665 : Int) * (243258141394478966817260694478513068337463140077820967375472936935178505762380514483636756986121011426214760725010999 : Int) * (((99 * 2 ^ 418 : Nat) : Int) : Int) = (-5470524740230463757899588645117988240763125505452049412369406848913670193905828987637632908395973970126554539238587058770757335 : Int) * 274877906944 * ((99 * 2 ^ 380 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanH0) = N3.frac (-5470524740230463757899588645117988240763125505452049412369406848913670193905828987637632908395973970126554539238587058770757335) (((99 * 2 ^ 418 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082E2AtanDown) = N3.frac (22488557665) (274877906944) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22488557665) (274877906944))
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 456 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 456 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22488557665 : Int) * (16731667557087657373800934897450327060430753114253633920308971593008417845843265830153655559768175572468901758064199462890625 : Int) * (((1 * 2 ^ 494 : Nat) : Int) : Int) = (376271070689175462310484784672222541571606931149271179852668322286216715556661364173334578866394470393311283605446628393277847900390625 : Int) * 274877906944 * ((1 * 2 ^ 456 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082E2AtanDown) * q11EdgeS005G005082E2AtanP6) = N3.frac (376271070689175462310484784672222541571606931149271179852668322286216715556661364173334578866394470393311283605446628393277847900390625) (((1 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (376271070689175462310484784672222541571606931149271179852668322286216715556661364173334578866394470393311283605446628393277847900390625 : Int) * 1 * (((13 * 2 ^ 494 : Nat) : Int) : Int) = (376271070689175462310484784672222541571606931149271179852668322286216715556661364173334578866394470393311283605446628393277847900390625 : Int) * ((1 * 2 ^ 494 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082E2AtanDown) * q11EdgeS005G005082E2AtanP6) / (13 : Rat)) = N3.frac (376271070689175462310484784672222541571606931149271179852668322286216715556661364173334578866394470393311283605446628393277847900390625) (((13 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt33 : ((-5470524740230463757899588645117988240763125505452049412369406848913670193905828987637632908395973970126554539238587058770757335 : Int) * ((13 * 2 ^ 494 : Nat) : Int) - (376271070689175462310484784672222541571606931149271179852668322286216715556661364173334578866394470393311283605446628393277847900390625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanH0) - (((-q11EdgeS005G005082E2AtanDown) * q11EdgeS005G005082E2AtanP6) / (13 : Rat))) = N3.frac (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((99 * 2 ^ 418 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 418 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt36 : (((13 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt38 : ((-5470524740230463757899588645117988240763125505452049412369406848913670193905828987637632908395973970126554539238587058770757335 : Int) * ((13 * 2 ^ 494 : Nat) : Int) + (376271070689175462310484784672222541571606931149271179852668322286216715556661364173334578866394470393311283605446628393277847900390625 : Int) * ((99 * 2 ^ 418 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5373435116810453798936495161551947590405881509658235405463070337158312628100975077335960776903911610282267906804490883105135372229784760976799429041405 : Int) * ((99 * 2 ^ 418 : Nat) : Int) * ((13 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanH0) + (((-q11EdgeS005G005082E2AtanDown) * q11EdgeS005G005082E2AtanP6) / (13 : Rat))) = N3.frac (-5373435116810453798936495161551947590405881509658235405463070337158312628100975077335960776903911610282267906804490883105135372229784760976799429041405) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-89954230659 : Int) * 274877906944 - (-22488557665 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082E2AtanUp - q11EdgeS005G005082E2AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt48 : ((-5373435116810453798936495161551947590405881509658235405463070337158312628100975077335960776903911610282267906804490883105135372229784760976799429041405 : Int) * 1099511627776 + (1 : Int) * ((1287 * 2 ^ 494 : Nat) : Int)) * (((1287 * 2 ^ 494 : Nat) : Int) : Int) = (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanH0) + (((-q11EdgeS005G005082E2AtanDown) * q11EdgeS005G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G005082E2AtanUp - q11EdgeS005G005082E2AtanDown)) = N3.frac (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997) (((1287 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082E2AtanSeries.lo = N3.frac (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55fea978b44bb205
  have hBridge53 : q11EdgeS005G005082E2AtanSeries.hi = N3.frac (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_261fd846122e01eb
  have hInt54 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt55 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt56 : (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanH0) - (((-q11EdgeS005G005082E2AtanDown) * q11EdgeS005G005082E2AtanP6) / (13 : Rat))) = q11EdgeS005G005082E2AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt59 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt60 : (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) = (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082E2AtanDown * q11EdgeS005G005082E2AtanH0) + (((-q11EdgeS005G005082E2AtanDown) * q11EdgeS005G005082E2AtanP6) / (13 : Rat))) + (q11EdgeS005G005082E2AtanUp - q11EdgeS005G005082E2AtanDown)) = q11EdgeS005G005082E2AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_237a4f1cce0af6d7 : q11EdgeS005G005082E2AtanShifted.lo = N3.frac (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_7e6f1ecb7eed9d56 : q11EdgeS005G005082E2AtanShifted.hi = N3.frac (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanShifted_exact : atanS q11EdgeS005G005082E2AtanReduced = q11EdgeS005G005082E2AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082E2AtanReduced q11EdgeS005G005082E2AtanRatio q11EdgeS005G005082E2AtanIndex q11EdgeS005G005082E2AtanSeries q11EdgeS005G005082E2AtanShifted
    q11EdgeS005G005082E2AtanIndex_exact q11EdgeS005G005082E2AtanRatio_exact q11EdgeS005G005082E2AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082E2AtanSeries.lo = N3.frac (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_55fea978b44bb205
  have hBridge9 : q11EdgeS005G005082E2AtanSeries.hi = N3.frac (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997) (((1287 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_261fd846122e01eb
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt12 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-5373435116810528300608491618293485066393246609721466583635437892851923456428787748245640995854017930528883452909628758739289250662206629990683706385155 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G005082E2AtanSeries.lo) = N3.frac (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((1287 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1287 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1286)
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((1287 * 2 ^ 494 : Nat) : Int) + (-5373435116750585546893714613191180886997762352172594673865977323169046843374864180452636416755379905817076629436381995725470439685755382909853697055997 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) = (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Int) * 1000000000000000000000 * ((1287 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G005082E2AtanSeries.hi) = N3.frac (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082E2AtanShifted.lo = N3.frac (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_237a4f1cce0af6d7
  have hBridge21 : q11EdgeS005G005082E2AtanShifted.hi = N3.frac (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e6f1ecb7eed9d56
  have hInt22 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G005082E2AtanSeries.lo) = q11EdgeS005G005082E2AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G005082E2AtanSeries.hi) = q11EdgeS005G005082E2AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082E2AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_4a3b1e2bcce10559 : q11EdgeS005G005082E2AtanPositive.lo = N3.frac (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_00aafc73ad7ce050 : q11EdgeS005G005082E2AtanPositive.hi = N3.frac (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := by simp only [q11EdgeS005G005082E2AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082E2AtanPositive_exact : atanP q11EdgeS005G005082E2AtanMagnitude = q11EdgeS005G005082E2AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082E2AtanMagnitude q11EdgeS005G005082E2AtanReduced q11EdgeS005G005082E2AtanShifted q11EdgeS005G005082E2AtanPositive
    q11EdgeS005G005082E2AtanReduced_exact q11EdgeS005G005082E2AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E2AtanMagnitude = N3.frac (254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (254959240577414729399 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082E2AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082E2AtanShifted.lo = N3.frac (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_237a4f1cce0af6d7
  have hBridge10 : q11EdgeS005G005082E2AtanShifted.hi = N3.frac (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_7e6f1ecb7eed9d56
  have hBridge11 : q11EdgeS005G005082E2AtanPositive.lo = N3.frac (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a3b1e2bcce10559
  have hBridge12 : q11EdgeS005G005082E2AtanPositive.hi = N3.frac (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00aafc73ad7ce050
  have hInt13 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082E2AtanShifted.lo = q11EdgeS005G005082E2AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 494 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) = (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082E2AtanShifted.hi = q11EdgeS005G005082E2AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082E2AtanValue_exact : atanI q11EdgeS005G005082E2AtanArgument = q11EdgeS005G005082E2AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082E2AtanArgument q11EdgeS005G005082E2AtanMagnitude q11EdgeS005G005082E2AtanPositive q11EdgeS005G005082E2AtanValue
    q11EdgeS005G005082E2AtanMagnitude_exact q11EdgeS005G005082E2AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E2AtanArgument = N3.frac (-254959240577414729399) (404981560470000000000) := by simp only [q11EdgeS005G005082E2AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-254959240577414729399 : Int) * 1 < (0 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082E2AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082E2AtanPositive.lo = N3.frac (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_4a3b1e2bcce10559
  have hBridge10 : q11EdgeS005G005082E2AtanPositive.hi = N3.frac (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := root158SharedFracBridge_00aafc73ad7ce050
  have hBridge11 : (-q11EdgeS005G005082E2AtanPositive.hi) = N3.frac (-17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087) (((613689422607421875 * 2 ^ 494 : Nat) : Int)))
  have hInt12 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : (-617782617156 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) ≤ (-17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 14642916181363336933871169616267218466047507259560408521808141606712728876552354832323407976679746011273048620225941246013439194446614464531140401659730203114353983488 rfl
  have hInt14 : (-17636091914899864814531501916988919224686747592070478409495611364944961449187551434380479885134405710566453592946481533960461423577446363165838904866316434183627525087 : Int) * 1099511627776 < ((-617782617156 : Int)+1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 16745289945641991205098483780168758373784100628016293596596038135770501028612007301229982293966458417498023726283826907630635373516229466634449102340269796885646016511 rfl
  have hBridge15 : (rdn (-q11EdgeS005G005082E2AtanPositive.hi)) = N3.frac (-617782617156) 1099511627776 := root129_rdn_cert (-617782617156 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G005082E2AtanPositive.lo) = N3.frac (-17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833) (((613689422607421875 * 2 ^ 494 : Nat) : Int)))
  have hInt17 : 0 < ((613689422607421875 * 2 ^ 494) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 494 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((-617782617154 : Int)-1) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) < (-17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 14681976548482712857650614761034432393380703133326537183504796123305425638586598078646060324425341891125184583579351864563051150895536958889090872701850415656014446591 rfl
  have hInt19 : (-17636091914871281882163889629296865593231907530830990565280663137144819223419014327795781794742906535929177619156258893005478225940804431449024392805430807354512716833 : Int) * 1099511627776 ≤ (-617782617154 : Int) * ((613689422607421875 * 2 ^ 494 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 16706229578522615281319038635401544446450904754250164934899383619177804266577764054907329946220862537645887762930416289081023417067306972276498631298149584343985553408 rfl
  have hBridge20 : (rup (-q11EdgeS005G005082E2AtanPositive.lo)) = N3.frac (-617782617154) 1099511627776 := root129_rup_cert (-617782617154 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G005082E2AtanValue.lo = N3.frac (-154445654289) (274877906944) := by simp only [q11EdgeS005G005082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G005082E2AtanValue.hi = N3.frac (-308891308577) (549755813888) := by simp only [q11EdgeS005G005082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-617782617156 : Int) * 274877906944 = (-154445654289 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G005082E2AtanPositive.hi)) = q11EdgeS005G005082E2AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-617782617154 : Int) * 549755813888 = (-308891308577 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G005082E2AtanPositive.lo)) = q11EdgeS005G005082E2AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G005082E2 : EV := ⟨⟨((-147307751395 : Rat) / 1099511627776), ((-147307751391 : Rat) / 1099511627776)⟩, ⟨((648236938147 : Rat) / 2199023255552), ((648236938149 : Rat) / 2199023255552)⟩, ⟨((-154445654289 : Rat) / 274877906944), ((-308891308577 : Rat) / 549755813888)⟩⟩
theorem q11EdgeS005G005082E2AtU_exact : edge q11EdgeS005G005082E2U q11EdgeS005G005082Y = q11EdgeS005G005082E2 := by
  refine q11Edge082_exact q11EdgeS005G005082E2U q11EdgeS005G005082Y q11EdgeS005G005082E2LogArgument q11EdgeS005G005082E2AtanArgument q11EdgeS005G005082E2LogValue q11EdgeS005G005082E2AtanValue q11EdgeS005G005082E2
    q11EdgeS005G005082E2LogArgument_exact q11EdgeS005G005082E2AtanArgument_exact q11EdgeS005G005082E2LogValue_exact q11EdgeS005G005082E2AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082E2U = N3.frac (-254959240577414729399) (356375797868763245000) := by simp only [q11EdgeS005G005082E2U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge11 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : 0 < (1 : Int) := by decide +kernel
  have hInt13 : 0 < (2 : Int) := by decide +kernel
  have hInt14 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge11] using N3.le hInt12 hInt13 hInt14
  have hInt16 : 0 < (356375797868763245000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-254959240577414729399 : Int) * 1 < (0 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge19 : q11EdgeS005G005082E2U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082E2LogValue.lo = N3.frac (648236938147) (1099511627776) := by simp only [q11EdgeS005G005082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082E2LogValue.hi = N3.frac (648236938149) (1099511627776) := by simp only [q11EdgeS005G005082E2LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (648236938147 : Int) * (2199023255552 : Int) = (648236938147 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.lo) = N3.frac (648236938147) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (648236938149 : Int) * (2199023255552 : Int) = (648236938149 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.hi) = N3.frac (648236938149) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082E2AtanValue.lo = N3.frac (-154445654289) (274877906944) := by simp only [q11EdgeS005G005082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082E2AtanValue.hi = N3.frac (-308891308577) (549755813888) := by simp only [q11EdgeS005G005082E2AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((648236938149 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1550786317403 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.hi) - (1 : Rat)) = N3.frac (-1550786317403) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-254959240577414729399 : Int) * (-1550786317403 : Int) * (783678667229309254267819786240000 : Int) = (395387301782914515538924969430797 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.hi) - (1 : Rat))) = N3.frac (395387301782914515538924969430797) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (-154445654289 : Int) * (153062239693224463724183552 : Int) = (-97730690752764638055984375 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.lo) = N3.frac (-97730690752764638055984375) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((395387301782914515538924969430797 : Int) * 153062239693224463724183552 + (-97730690752764638055984375 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (-104993834871240431307715030569203 : Int) * 783678667229309254267819786240000 * 153062239693224463724183552 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.lo)) = N3.frac (-104993834871240431307715030569203) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((648236938147 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1550786317405 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.lo) - (1 : Rat)) = N3.frac (-1550786317405) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-254959240577414729399 : Int) * (-1550786317405 : Int) * (156735733445861850853563957248000 : Int) = (79077460356684886804015959777919 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.lo) - (1 : Rat))) = N3.frac (79077460356684886804015959777919) (156735733445861850853563957248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (-308891308577 : Int) * (306124479386448927448367104 : Int) = (-195461381504896492423734375 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.hi) = N3.frac (-195461381504896492423734375) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (4236100903942212185231458304000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((79077460356684886804015959777919 : Int) * 306124479386448927448367104 + (-195461381504896492423734375 : Int) * 156735733445861850853563957248000) * (4236100903942212185231458304000 : Int) = (-567534242535732900457730816813 : Int) * 156735733445861850853563957248000 * 306124479386448927448367104 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.hi)) = N3.frac (-567534242535732900457730816813) (4236100903942212185231458304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt79 : (-147307751395 : Int) * 783678667229309254267819786240000 ≤ (-104993834871240431307715030569203 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-104993834871240431307715030569203 : Int) * 1099511627776 < ((-147307751395 : Int)+1) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.lo))) = N3.frac (-147307751395) 1099511627776 := root129_rdn_cert (-147307751395 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (4236100903942212185231458304000 : Nat) := by decide +kernel
  have hInt83 : ((-147307751391 : Int)-1) * 4236100903942212185231458304000 < (-567534242535732900457730816813 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-567534242535732900457730816813 : Int) * 1099511627776 ≤ (-147307751391 : Int) * 4236100903942212185231458304000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.hi))) = N3.frac (-147307751391) 1099511627776 := root129_rup_cert (-147307751391 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082E2.g.lo = N3.frac (-147307751395) (1099511627776) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-147307751395 : Int) * 1099511627776 = (-147307751395 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.lo))) = q11EdgeS005G005082E2.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082E2.g.hi = N3.frac (-147307751391) (1099511627776) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-147307751391 : Int) * 1099511627776 = (-147307751391 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082E2U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082E2AtanValue.hi))) = q11EdgeS005G005082E2.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082E2.l.lo = N3.frac (648236938147) (2199023255552) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (648236938147 : Int) * 2199023255552 = (648236938147 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.lo) = q11EdgeS005G005082E2.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082E2.l.hi = N3.frac (648236938149) (2199023255552) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (648236938149 : Int) * 2199023255552 = (648236938149 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082E2LogValue.hi) = q11EdgeS005G005082E2.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082E2.a.lo = N3.frac (-154445654289) (274877906944) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-154445654289 : Int) * 274877906944 = (-154445654289 : Int) * 274877906944 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082E2AtanValue.lo = q11EdgeS005G005082E2.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082E2.a.hi = N3.frac (-308891308577) (549755813888) := by simp only [q11EdgeS005G005082E2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-308891308577 : Int) * 549755813888 = (-308891308577 : Int) * 549755813888 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082E2AtanValue.hi = q11EdgeS005G005082E2.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082E2_exact : edge (q11EdgeS005G005082X - 2) q11EdgeS005G005082Y = q11EdgeS005G005082E2 := by
  rw [q11EdgeS005G005082E2U_exact]
  exact q11EdgeS005G005082E2AtU_exact

end Li2Lean.P0.Q11Data
end
