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

def q11EdgeS005G005082F01U : Rat := ((992356051963256628101 : Rat) / 356375797868763245000)
def q11EdgeS005G005082F01LogArgument : Rat := ((1148780598188817955672531309882508222866201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082F01AtanArgument : Rat := ((992356051963256628101 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082F01U_exact : q11EdgeS005G005082X + frequencyEdge 1 = q11EdgeS005G005082F01U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 1 = N3.frac (3) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 2 + (3 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (992356051963256628101 : Int) * 356375797868763245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X + frequencyEdge 1) = N3.frac (992356051963256628101) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082F01U = N3.frac (992356051963256628101) (356375797868763245000) := by simp only [q11EdgeS005G005082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (992356051963256628101 : Int) * 356375797868763245000 = (992356051963256628101 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X + frequencyEdge 1) = q11EdgeS005G005082F01U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082F01LogArgument_exact : q11EdgeS005G005082F01U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082F01LogArgument := by
  have hBridge1 : q11EdgeS005G005082F01U = N3.frac (992356051963256628101) (356375797868763245000) := by simp only [q11EdgeS005G005082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (992356051963256628101 : Int) * (992356051963256628101 : Int) * (127003709306597597437112105862930025000000 : Int) = (984770533868101689051631309882508222866201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01U * q11EdgeS005G005082F01U) = N3.frac (984770533868101689051631309882508222866201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01U ^ 2) = (q11EdgeS005G005082F01U * q11EdgeS005G005082F01U) := pow_two q11EdgeS005G005082F01U
  have hBridge8 : (q11EdgeS005G005082F01U ^ 2) = N3.frac (984770533868101689051631309882508222866201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((984770533868101689051631309882508222866201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (1148780598188817955672531309882508222866201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082F01U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (1148780598188817955672531309882508222866201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082F01LogArgument = N3.frac (1148780598188817955672531309882508222866201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1148780598188817955672531309882508222866201 : Int) * 127003709306597597437112105862930025000000 = (1148780598188817955672531309882508222866201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082F01U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082F01LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082F01AtanArgument_exact : q11EdgeS005G005082F01U / q11EdgeS005G005082Y = q11EdgeS005G005082F01AtanArgument := by
  have hBridge1 : q11EdgeS005G005082F01U = N3.frac (992356051963256628101) (356375797868763245000) := by simp only [q11EdgeS005G005082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (992356051963256628101 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (992356051963256628101 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F01U / q11EdgeS005G005082Y) = N3.frac (992356051963256628101) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082F01AtanArgument = N3.frac (992356051963256628101) (404981560470000000000) := by simp only [q11EdgeS005G005082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (992356051963256628101 : Int) * 404981560470000000000 = (992356051963256628101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F01U / q11EdgeS005G005082Y) = q11EdgeS005G005082F01AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082F01LogK : Int := 3
def q11EdgeS005G005082F01LogDown : Rat := ((310792503711 : Rat) / 274877906944)
def q11EdgeS005G005082F01LogUp : Rat := ((1243170014845 : Rat) / 1099511627776)
def q11EdgeS005G005082F01LogY : Rat := ((35914596767 : Rat) / 585670410655)
theorem q11EdgeS005G005082F01LogK_exact : logRed q11EdgeS005G005082F01LogArgument = q11EdgeS005G005082F01LogK := by
  have hBridge1 : q11EdgeS005G005082F01LogArgument = N3.frac (1148780598188817955672531309882508222866201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-57256252818807728123519357684248148426199 : Int) * 1148780598188817955672531309882508222866201 + (517897254516040017489413968174219353792124 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082F01LogArgument.num = (1148780598188817955672531309882508222866201 : Int) ∧ q11EdgeS005G005082F01LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (-57256252818807728123519357684248148426199) (517897254516040017489413968174219353792124) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 1148780598188817955672531309882508222866201 := by decide +kernel
  have hInt6 : (1148780598188817955672531309882508222866201 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 1148780598188817955672531309882508222866201 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt12 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge14 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (3 : Int) = (8 : Rat) := hBridge14
  have hBridge16 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1016029674452780779496896846903440200000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1148780598188817955672531309882508222866201 : Int) * 1 * (1016029674452780779496896846903440200000000 : Int) = (1148780598188817955672531309882508222866201 : Int) * 127003709306597597437112105862930025000000 * (8 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F01LogArgument / pow2z (3 : Int)) = N3.frac (1148780598188817955672531309882508222866201) (1016029674452780779496896846903440200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1016029674452780779496896846903440200000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (1148780598188817955672531309882508222866201 : Int) * 3 ≤ (4 : Int) * 1016029674452780779496896846903440200000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082F01LogArgument / pow2z (3 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (1016029674452780779496896846903440200000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 1016029674452780779496896846903440200000000 ≤ (1148780598188817955672531309882508222866201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082F01LogArgument / pow2z (3 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 136 = 3 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082F01LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082F01LogArgument.den : Int) = 3 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 1148780598188817955672531309882508222866201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 3
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082F01LogArgument (3) he hBridge42 hBridge46
theorem q11EdgeS005G005082F01LogDown_exact : rdn (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK) = q11EdgeS005G005082F01LogDown := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogArgument = N3.frac (1148780598188817955672531309882508222866201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016029674452780779496896846903440200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1148780598188817955672531309882508222866201 : Int) * 1 * (1016029674452780779496896846903440200000000 : Int) = (1148780598188817955672531309882508222866201 : Int) * 127003709306597597437112105862930025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK) = N3.frac (1148780598188817955672531309882508222866201) (1016029674452780779496896846903440200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1016029674452780779496896846903440200000000 : Nat) := by decide +kernel
  have hInt17 : (1243170014844 : Int) * 1016029674452780779496896846903440200000000 ≤ (1148780598188817955672531309882508222866201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1148780598188817955672531309882508222866201 : Int) * 1099511627776 < ((1243170014844 : Int)+1) * 1016029674452780779496896846903440200000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK)) = N3.frac (1243170014844) 1099511627776 := root129_rdn_cert (1243170014844 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F01LogDown = N3.frac (310792503711) (274877906944) := by simp only [q11EdgeS005G005082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1243170014844 : Int) * 274877906944 = (310792503711 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK)) = q11EdgeS005G005082F01LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F01LogUp_exact : rup (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK) = q11EdgeS005G005082F01LogUp := by
  have hBridge1 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt2 : 0 ≤ (3 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 3) = 8 := by decide +kernel
  have hBridge4 : pow2z (3 : Int) = (8 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (3 : Int) = (8 : Rat) := hBridge4
  have hBridge6 : pow2z (3 : Int) = N3.frac (8) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F01LogK = pow2z (3 : Int) := by simp only [q11EdgeS005G005082F01LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F01LogK = N3.frac (8) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogArgument = N3.frac (1148780598188817955672531309882508222866201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016029674452780779496896846903440200000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1148780598188817955672531309882508222866201 : Int) * 1 * (1016029674452780779496896846903440200000000 : Int) = (1148780598188817955672531309882508222866201 : Int) * 127003709306597597437112105862930025000000 * (8 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK) = N3.frac (1148780598188817955672531309882508222866201) (1016029674452780779496896846903440200000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (1016029674452780779496896846903440200000000 : Nat) := by decide +kernel
  have hInt17 : ((1243170014845 : Int)-1) * 1016029674452780779496896846903440200000000 < (1148780598188817955672531309882508222866201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (1148780598188817955672531309882508222866201 : Int) * 1099511627776 ≤ (1243170014845 : Int) * 1016029674452780779496896846903440200000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK)) = N3.frac (1243170014845) 1099511627776 := root129_rup_cert (1243170014845 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F01LogUp = N3.frac (1243170014845) (1099511627776) := by simp only [q11EdgeS005G005082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1243170014845 : Int) * 1099511627776 = (1243170014845 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082F01LogArgument / pow2z q11EdgeS005G005082F01LogK)) = q11EdgeS005G005082F01LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F01LogY_exact : logCoordinate q11EdgeS005G005082F01LogDown = q11EdgeS005G005082F01LogY := by
  have hBridge1 : q11EdgeS005G005082F01LogDown = N3.frac (310792503711) (274877906944) := by simp only [q11EdgeS005G005082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((310792503711 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (35914596767 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082F01LogDown - (1 : Rat)) = N3.frac (35914596767) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((310792503711 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (585670410655 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F01LogDown + (1 : Rat)) = N3.frac (585670410655) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35914596767 : Int) * 274877906944 * (585670410655 : Int) = (35914596767 : Int) * 274877906944 * (585670410655 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082F01LogDown - (1 : Rat)) / (q11EdgeS005G005082F01LogDown + (1 : Rat))) = N3.frac (35914596767) (585670410655) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082F01LogDown = ((q11EdgeS005G005082F01LogDown - (1 : Rat)) / (q11EdgeS005G005082F01LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082F01LogDown = N3.frac (35914596767) (585670410655) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35914596767 : Int) * 585670410655 = (35914596767 : Int) * 585670410655 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082F01LogDown = q11EdgeS005G005082F01LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082F01LogH0 : Rat := ((470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316 : Rat) / 470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875)
def q11EdgeS005G005082F01LogH1 : Rat := ((457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569 : Rat) / 1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875)
def q11EdgeS005G005082F01LogH2 : Rat := ((801222721383753599259946453103407534587516628891989536209253318601156896 : Rat) / 3995350577368318244855559052803545338223000714407544136352379034247171875)
def q11EdgeS005G005082F01LogH3 : Rat := ((11682090836626342596379837149450809933257033095023 : Rat) / 81535430189747839375106065315498166014403193283125)
def q11EdgeS005G005082F01LogH4 : Rat := ((3784716853433185574489876 : Rat) / 33957973161762837415373475)
def q11EdgeS005G005082F01LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F01LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F01LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F01LogP1 : Rat := ((1289858260936206852289 : Rat) / 343009829916796337529025)
def q11EdgeS005G005082F01LogP2 : Rat := ((1663734333305375883863616384552877464539521 : Rat) / 117655743419549551767829820080083933642717450625)
def q11EdgeS005G005082F01LogP3 : Rat := ((2145981473817131669435250240320792927558614232047528172249813569 : Rat) / 40357076539073921665207667200035811497202027418258021579316959941890625)
def q11EdgeS005G005082F01LogP4 : Rat := ((2768011931819083574001492967489391105150820537666284357291178193019777300800570909441 : Rat) / 13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625)
def q11EdgeS005G005082F01LogP5 : Rat := ((3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449 : Rat) / 4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625)
def q11EdgeS005G005082F01LogP6 : Rat := ((4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761 : Rat) / 1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625)
theorem q11EdgeS005G005082F01LogH6_exact : hsum (q11EdgeS005G005082F01LogY ^ 2) 6 0 = q11EdgeS005G005082F01LogH6 := by
  have hBridge1 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge8 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082F01LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082F01LogH5_exact : hsum (q11EdgeS005G005082F01LogY ^ 2) 5 1 = q11EdgeS005G005082F01LogH5 := by
  have hBridge1 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge8 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F01LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F01LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1289858260936206852289 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 343009829916796337529025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH6)) = q11EdgeS005G005082F01LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 5 0 q11EdgeS005G005082F01LogH6 q11EdgeS005G005082F01LogH5 q11EdgeS005G005082F01LogH6_exact hBridge32
theorem q11EdgeS005G005082F01LogH4_exact : hsum (q11EdgeS005G005082F01LogY ^ 2) 4 2 = q11EdgeS005G005082F01LogH4 := by
  have hBridge1 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge8 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogH4 = N3.frac (3784716853433185574489876) (33957973161762837415373475) := by simp only [q11EdgeS005G005082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F01LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F01LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3773108129084759712819275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1289858260936206852289 : Int) * (1 : Int) * (3773108129084759712819275 : Int) = (1289858260936206852289 : Int) * 343009829916796337529025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH5) = N3.frac (1289858260936206852289) (3773108129084759712819275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3773108129084759712819275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (33957973161762837415373475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3773108129084759712819275 + (1289858260936206852289 : Int) * 9) * (33957973161762837415373475 : Int) = (3784716853433185574489876 : Int) * 9 * 3773108129084759712819275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH5)) = N3.frac (3784716853433185574489876) (33957973161762837415373475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (33957973161762837415373475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (33957973161762837415373475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3784716853433185574489876 : Int) * 33957973161762837415373475 = (3784716853433185574489876 : Int) * 33957973161762837415373475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH5)) = q11EdgeS005G005082F01LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 4 1 q11EdgeS005G005082F01LogH5 q11EdgeS005G005082F01LogH4 q11EdgeS005G005082F01LogH5_exact hBridge32
theorem q11EdgeS005G005082F01LogH3_exact : hsum (q11EdgeS005G005082F01LogY ^ 2) 3 3 = q11EdgeS005G005082F01LogH3 := by
  have hBridge1 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge8 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogH3 = N3.frac (11682090836626342596379837149450809933257033095023) (81535430189747839375106065315498166014403193283125) := by simp only [q11EdgeS005G005082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F01LogH4 = N3.frac (3784716853433185574489876) (33957973161762837415373475) := by simp only [q11EdgeS005G005082F01LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (33957973161762837415373475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11647918598535405625015152187928309430629027611875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1289858260936206852289 : Int) * (3784716853433185574489876 : Int) * (11647918598535405625015152187928309430629027611875 : Int) = (4881748298705281623526423074642928946857926164 : Int) * 343009829916796337529025 * 33957973161762837415373475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH4) = N3.frac (4881748298705281623526423074642928946857926164) (11647918598535405625015152187928309430629027611875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11647918598535405625015152187928309430629027611875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (81535430189747839375106065315498166014403193283125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11647918598535405625015152187928309430629027611875 + (4881748298705281623526423074642928946857926164 : Int) * 7) * (81535430189747839375106065315498166014403193283125 : Int) = (11682090836626342596379837149450809933257033095023 : Int) * 7 * 11647918598535405625015152187928309430629027611875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH4)) = N3.frac (11682090836626342596379837149450809933257033095023) (81535430189747839375106065315498166014403193283125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (81535430189747839375106065315498166014403193283125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81535430189747839375106065315498166014403193283125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11682090836626342596379837149450809933257033095023 : Int) * 81535430189747839375106065315498166014403193283125 = (11682090836626342596379837149450809933257033095023 : Int) * 81535430189747839375106065315498166014403193283125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH4)) = q11EdgeS005G005082F01LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 3 2 q11EdgeS005G005082F01LogH4 q11EdgeS005G005082F01LogH3 q11EdgeS005G005082F01LogH4_exact hBridge32
theorem q11EdgeS005G005082F01LogH2_exact : hsum (q11EdgeS005G005082F01LogY ^ 2) 2 4 = q11EdgeS005G005082F01LogH2 := by
  have hBridge1 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge8 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogH2 = N3.frac (801222721383753599259946453103407534587516628891989536209253318601156896) (3995350577368318244855559052803545338223000714407544136352379034247171875) := by simp only [q11EdgeS005G005082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F01LogH3 = N3.frac (11682090836626342596379837149450809933257033095023) (81535430189747839375106065315498166014403193283125) := by simp only [q11EdgeS005G005082F01LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81535430189747839375106065315498166014403193283125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1289858260936206852289 : Int) * (11682090836626342596379837149450809933257033095023 : Int) * (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) = (2152605910089950288834642542698466942916486010480708938777511751722521 : Int) * 343009829916796337529025 * 81535430189747839375106065315498166014403193283125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH3) = N3.frac (2152605910089950288834642542698466942916486010480708938777511751722521) (3995350577368318244855559052803545338223000714407544136352379034247171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 3995350577368318244855559052803545338223000714407544136352379034247171875 + (2152605910089950288834642542698466942916486010480708938777511751722521 : Int) * 5) * (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) = (801222721383753599259946453103407534587516628891989536209253318601156896 : Int) * 5 * 3995350577368318244855559052803545338223000714407544136352379034247171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH3)) = N3.frac (801222721383753599259946453103407534587516628891989536209253318601156896) (3995350577368318244855559052803545338223000714407544136352379034247171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (801222721383753599259946453103407534587516628891989536209253318601156896 : Int) * 3995350577368318244855559052803545338223000714407544136352379034247171875 = (801222721383753599259946453103407534587516628891989536209253318601156896 : Int) * 3995350577368318244855559052803545338223000714407544136352379034247171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH3)) = q11EdgeS005G005082F01LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 2 3 q11EdgeS005G005082F01LogH3 q11EdgeS005G005082F01LogH2 q11EdgeS005G005082F01LogH3_exact hBridge32
theorem q11EdgeS005G005082F01LogH1_exact : hsum (q11EdgeS005G005082F01LogY ^ 2) 1 5 = q11EdgeS005G005082F01LogH1 := by
  have hBridge1 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge8 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogH1 = N3.frac (457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569) (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875) := by simp only [q11EdgeS005G005082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F01LogH2 = N3.frac (801222721383753599259946453103407534587516628891989536209253318601156896) (3995350577368318244855559052803545338223000714407544136352379034247171875) := by simp only [q11EdgeS005G005082F01LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3995350577368318244855559052803545338223000714407544136352379034247171875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1289858260936206852289 : Int) * (801222721383753599259946453103407534587516628891989536209253318601156896 : Int) * (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) = (1033463746026623411779282227279861631368575340039832190241488558891303906504177310237985734944 : Int) * 343009829916796337529025 * 3995350577368318244855559052803545338223000714407544136352379034247171875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH2) = N3.frac (1033463746026623411779282227279861631368575340039832190241488558891303906504177310237985734944) (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 + (1033463746026623411779282227279861631368575340039832190241488558891303906504177310237985734944 : Int) * 3) * (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) = (457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569 : Int) * 3 * 1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH2)) = N3.frac (457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569) (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569 : Int) * 1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 = (457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569 : Int) * 1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH2)) = q11EdgeS005G005082F01LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 1 4 q11EdgeS005G005082F01LogH2 q11EdgeS005G005082F01LogH1 q11EdgeS005G005082F01LogH2_exact hBridge32
theorem q11EdgeS005G005082F01LogH0_exact : hsum (q11EdgeS005G005082F01LogY ^ 2) 0 6 = q11EdgeS005G005082F01LogH0 := by
  have hBridge1 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge8 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F01LogH0 = N3.frac (470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316) (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875) := by simp only [q11EdgeS005G005082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F01LogH1 = N3.frac (457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569) (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875) := by simp only [q11EdgeS005G005082F01LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1289858260936206852289 : Int) * (457848304413053585965524297669835278377972146513865921253849741423374052288031317710915311125569 : Int) * (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) = (590559417702812339580652355979603156250250718586207527944450784603456988954742690270524704558573992135864055114077441 : Int) * 343009829916796337529025 * 1370444522001080887661235046327666250239810713521478267190824758593448245144581421202031976171875 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH1) = N3.frac (590559417702812339580652355979603156250250718586207527944450784603456988954742690270524704558573992135864055114077441) (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 + (590559417702812339580652355979603156250250718586207527944450784603456988954742690270524704558573992135864055114077441 : Int) * 1) * (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) = (470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316 : Int) * 1 * 470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH1)) = N3.frac (470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316) (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316 : Int) * 470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 = (470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316 : Int) * 470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F01LogY ^ 2) * q11EdgeS005G005082F01LogH1)) = q11EdgeS005G005082F01LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 0 5 q11EdgeS005G005082F01LogH1 q11EdgeS005G005082F01LogH0 q11EdgeS005G005082F01LogH1_exact hBridge32
theorem q11EdgeS005G005082F01LogP0_exact : (q11EdgeS005G005082F01LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F01LogP0 := by
  have hBridge1 : q11EdgeS005G005082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F01LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082F01LogP1_exact : (q11EdgeS005G005082F01LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F01LogP1 := by
  have hBridge1 : q11EdgeS005G005082F01LogP1 = N3.frac (1289858260936206852289) (343009829916796337529025) := by simp only [q11EdgeS005G005082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F01LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F01LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge10 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1289858260936206852289 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 1 * 343009829916796337529025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogP0 * (q11EdgeS005G005082F01LogY ^ 2)) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1289858260936206852289 : Int) * 343009829916796337529025 = (1289858260936206852289 : Int) * 343009829916796337529025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F01LogP0 * (q11EdgeS005G005082F01LogY ^ 2)) = q11EdgeS005G005082F01LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 0 q11EdgeS005G005082F01LogP0 q11EdgeS005G005082F01LogP1 q11EdgeS005G005082F01LogP0_exact hBridge19
theorem q11EdgeS005G005082F01LogP2_exact : (q11EdgeS005G005082F01LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F01LogP2 := by
  have hBridge1 : q11EdgeS005G005082F01LogP2 = N3.frac (1663734333305375883863616384552877464539521) (117655743419549551767829820080083933642717450625) := by simp only [q11EdgeS005G005082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F01LogP1 = N3.frac (1289858260936206852289) (343009829916796337529025) := by simp only [q11EdgeS005G005082F01LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge10 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge9.trans hBridge8
  have hInt11 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (117655743419549551767829820080083933642717450625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1289858260936206852289 : Int) * (1289858260936206852289 : Int) * (117655743419549551767829820080083933642717450625 : Int) = (1663734333305375883863616384552877464539521 : Int) * 343009829916796337529025 * 343009829916796337529025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogP1 * (q11EdgeS005G005082F01LogY ^ 2)) = N3.frac (1663734333305375883863616384552877464539521) (117655743419549551767829820080083933642717450625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (117655743419549551767829820080083933642717450625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (117655743419549551767829820080083933642717450625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1663734333305375883863616384552877464539521 : Int) * 117655743419549551767829820080083933642717450625 = (1663734333305375883863616384552877464539521 : Int) * 117655743419549551767829820080083933642717450625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F01LogP1 * (q11EdgeS005G005082F01LogY ^ 2)) = q11EdgeS005G005082F01LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 1 q11EdgeS005G005082F01LogP1 q11EdgeS005G005082F01LogP2 q11EdgeS005G005082F01LogP1_exact hBridge19
theorem q11EdgeS005G005082F01LogP3_exact : (q11EdgeS005G005082F01LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F01LogP3 := by
  have hBridge1 : q11EdgeS005G005082F01LogP3 = N3.frac (2145981473817131669435250240320792927558614232047528172249813569) (40357076539073921665207667200035811497202027418258021579316959941890625) := by simp only [q11EdgeS005G005082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F01LogP2 = N3.frac (1663734333305375883863616384552877464539521) (117655743419549551767829820080083933642717450625) := by simp only [q11EdgeS005G005082F01LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge10 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge9.trans hBridge8
  have hInt11 : (117655743419549551767829820080083933642717450625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (40357076539073921665207667200035811497202027418258021579316959941890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1663734333305375883863616384552877464539521 : Int) * (1289858260936206852289 : Int) * (40357076539073921665207667200035811497202027418258021579316959941890625 : Int) = (2145981473817131669435250240320792927558614232047528172249813569 : Int) * 117655743419549551767829820080083933642717450625 * 343009829916796337529025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogP2 * (q11EdgeS005G005082F01LogY ^ 2)) = N3.frac (2145981473817131669435250240320792927558614232047528172249813569) (40357076539073921665207667200035811497202027418258021579316959941890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (40357076539073921665207667200035811497202027418258021579316959941890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (40357076539073921665207667200035811497202027418258021579316959941890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2145981473817131669435250240320792927558614232047528172249813569 : Int) * 40357076539073921665207667200035811497202027418258021579316959941890625 = (2145981473817131669435250240320792927558614232047528172249813569 : Int) * 40357076539073921665207667200035811497202027418258021579316959941890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F01LogP2 * (q11EdgeS005G005082F01LogY ^ 2)) = q11EdgeS005G005082F01LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 2 q11EdgeS005G005082F01LogP2 q11EdgeS005G005082F01LogP3 q11EdgeS005G005082F01LogP2_exact hBridge19
theorem q11EdgeS005G005082F01LogP4_exact : (q11EdgeS005G005082F01LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F01LogP4 := by
  have hBridge1 : q11EdgeS005G005082F01LogP4 = N3.frac (2768011931819083574001492967489391105150820537666284357291178193019777300800570909441) (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625) := by simp only [q11EdgeS005G005082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F01LogP3 = N3.frac (2145981473817131669435250240320792927558614232047528172249813569) (40357076539073921665207667200035811497202027418258021579316959941890625) := by simp only [q11EdgeS005G005082F01LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge10 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge9.trans hBridge8
  have hInt11 : (40357076539073921665207667200035811497202027418258021579316959941890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2145981473817131669435250240320792927558614232047528172249813569 : Int) * (1289858260936206852289 : Int) * (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 : Int) = (2768011931819083574001492967489391105150820537666284357291178193019777300800570909441 : Int) * 40357076539073921665207667200035811497202027418258021579316959941890625 * 343009829916796337529025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogP3 * (q11EdgeS005G005082F01LogY ^ 2)) = N3.frac (2768011931819083574001492967489391105150820537666284357291178193019777300800570909441) (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2768011931819083574001492967489391105150820537666284357291178193019777300800570909441 : Int) * 13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 = (2768011931819083574001492967489391105150820537666284357291178193019777300800570909441 : Int) * 13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F01LogP3 * (q11EdgeS005G005082F01LogY ^ 2)) = q11EdgeS005G005082F01LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 3 q11EdgeS005G005082F01LogP3 q11EdgeS005G005082F01LogP4 q11EdgeS005G005082F01LogP3_exact hBridge19
theorem q11EdgeS005G005082F01LogP5_exact : (q11EdgeS005G005082F01LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F01LogP5 := by
  have hBridge1 : q11EdgeS005G005082F01LogP5 = N3.frac (3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449) (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625) := by simp only [q11EdgeS005G005082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F01LogP4 = N3.frac (2768011931819083574001492967489391105150820537666284357291178193019777300800570909441) (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625) := by simp only [q11EdgeS005G005082F01LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge10 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge9.trans hBridge8
  have hInt11 : (13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2768011931819083574001492967489391105150820537666284357291178193019777300800570909441 : Int) * (1289858260936206852289 : Int) * (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 : Int) = (3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449 : Int) * 13842873959606877653143788346744103537775865793146245123139644026196446920652337587899312890625 * 343009829916796337529025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogP4 * (q11EdgeS005G005082F01LogY ^ 2)) = N3.frac (3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449) (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449 : Int) * 4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 = (3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449 : Int) * 4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F01LogP4 * (q11EdgeS005G005082F01LogY ^ 2)) = q11EdgeS005G005082F01LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 4 q11EdgeS005G005082F01LogP4 q11EdgeS005G005082F01LogP5 q11EdgeS005G005082F01LogP4_exact hBridge19
theorem q11EdgeS005G005082F01LogP6_exact : (q11EdgeS005G005082F01LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F01LogP6 := by
  have hBridge1 : q11EdgeS005G005082F01LogP6 = N3.frac (4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761) (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625) := by simp only [q11EdgeS005G005082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F01LogP5 = N3.frac (3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449) (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625) := by simp only [q11EdgeS005G005082F01LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge10 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge9.trans hBridge8
  have hInt11 : (4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3570343056626833511342885271084664506629127073840982711934904057460407457513365578564461043521900682560449 : Int) * (1289858260936206852289 : Int) * (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 : Int) = (4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761 : Int) * 4748241842444404158072269942119297802303467395951997171912167875964246687630319644703183867102385428505315642587890625 * 343009829916796337529025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F01LogP5 * (q11EdgeS005G005082F01LogY ^ 2)) = N3.frac (4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761) (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761 : Int) * 1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 = (4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761 : Int) * 1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F01LogP5 * (q11EdgeS005G005082F01LogY ^ 2)) = q11EdgeS005G005082F01LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01LogY ^ 2) 5 q11EdgeS005G005082F01LogP5 q11EdgeS005G005082F01LogP6 q11EdgeS005G005082F01LogP5_exact hBridge19
def q11EdgeS005G005082F01LogPositive : QI := ⟨((302673563123 : Rat) / 137438953472), ((1210694252493 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082F01LogPositive_exact : logPos q11EdgeS005G005082F01LogArgument q11EdgeS005G005082F01LogK = q11EdgeS005G005082F01LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082F01LogArgument q11EdgeS005G005082F01LogK q11EdgeS005G005082F01LogDown q11EdgeS005G005082F01LogUp q11EdgeS005G005082F01LogY q11EdgeS005G005082F01LogH0 q11EdgeS005G005082F01LogP6 q11EdgeS005G005082F01LogPositive
    q11EdgeS005G005082F01LogDown_exact q11EdgeS005G005082F01LogUp_exact q11EdgeS005G005082F01LogY_exact q11EdgeS005G005082F01LogH0_exact q11EdgeS005G005082F01LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F01LogDown = N3.frac (310792503711) (274877906944) := by simp only [q11EdgeS005G005082F01LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F01LogUp = N3.frac (1243170014845) (1099511627776) := by simp only [q11EdgeS005G005082F01LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F01LogY = N3.frac (35914596767) (585670410655) := by simp only [q11EdgeS005G005082F01LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082F01LogH0 = N3.frac (470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316) (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875) := by simp only [q11EdgeS005G005082F01LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F01LogP6 = N3.frac (4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761) (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625) := by simp only [q11EdgeS005G005082F01LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (310792503711 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082F01LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (585670410655 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 585670410655 ≤ (35914596767 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G005082F01LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35914596767 : Int) * (470666501819698823988735376625790085584293522917833927547249070505063879064356387515885727547694731414162112671315249316 : Int) * (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 : Int) = (16903797624588955000939537601783127976546321464163878780931343707304922248173212900013828711725880039149999949759108386722212561372 : Int) * 585670410655 * 470075942401996011649154724269810482428043272199247720019304619720460422075401644825615202843136157422026248616201171875 := by decide +kernel
  have hBridge21 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0) = N3.frac (16903797624588955000939537601783127976546321464163878780931343707304922248173212900013828711725880039149999949759108386722212561372) (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (16903797624588955000939537601783127976546321464163878780931343707304922248173212900013828711725880039149999949759108386722212561372 : Int) * (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 : Int) = (33807595249177910001879075203566255953092642928327757561862687414609844496346425800027657423451760078299999899518216773444425122744 : Int) * 1 * 275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) = N3.frac (33807595249177910001879075203566255953092642928327757561862687414609844496346425800027657423451760078299999899518216773444425122744) (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (953877665227816739740815298776910935224005894650990399802932322067534019992926943236398586915565112920850028935000481982287421060209382114670277099609375 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35914596767 : Int) * (4605236485966348576886918942888477470221838539354277709230892278489864542345436104953018510889298491137635964613138555256517761 : Int) * (953877665227816739740815298776910935224005894650990399802932322067534019992926943236398586915565112920850028935000481982287421060209382114670277099609375 : Int) = (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687 : Int) * 585670410655 * 1628693626780670743122357781455557210702545005886200433017387780340729564721818673310825718336998222959763654264785698220357058376699462890625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) = N3.frac (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687) (953877665227816739740815298776910935224005894650990399802932322067534019992926943236398586915565112920850028935000481982287421060209382114670277099609375) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (585670410655 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (35914596767 : Int) * (35914596767 : Int) * (343009829916796337529025 : Int) = (1289858260936206852289 : Int) * 585670410655 * 585670410655 := by decide +kernel
  have hBridge36 : (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) = N3.frac (1289858260936206852289) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G005082F01LogY ^ 2) = (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogY) := pow_two q11EdgeS005G005082F01LogY
  have hBridge38 : (q11EdgeS005G005082F01LogY ^ 2) = N3.frac (1289858260936206852289) (343009829916796337529025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 343009829916796337529025 - (1289858260936206852289 : Int) * 1) * (343009829916796337529025 : Int) = (341719971655860130676736 : Int) * 1 * 343009829916796337529025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2)) = N3.frac (341719971655860130676736) (343009829916796337529025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (953877665227816739740815298776910935224005894650990399802932322067534019992926943236398586915565112920850028935000481982287421060209382114670277099609375 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (343009829916796337529025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (950290692263470236033412292782902370852095418572403658807581685035217079501511074407026054714325592915818810765976171706603364031630020916019200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (341719971655860130676736 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687 : Int) * 343009829916796337529025 * (950290692263470236033412292782902370852095418572403658807581685035217079501511074407026054714325592915818810765976171706603364031630020916019200000000000 : Int) = (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687 : Int) * 953877665227816739740815298776910935224005894650990399802932322067534019992926943236398586915565112920850028935000481982287421060209382114670277099609375 * (341719971655860130676736 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))) = N3.frac (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687) (950290692263470236033412292782902370852095418572403658807581685035217079501511074407026054714325592915818810765976171706603364031630020916019200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (950290692263470236033412292782902370852095418572403658807581685035217079501511074407026054714325592915818810765976171706603364031630020916019200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687 : Int) * (475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 : Int) = (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687 : Int) * 1 * 950290692263470236033412292782902370852095418572403658807581685035217079501511074407026054714325592915818810765976171706603364031630020916019200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2)))) = N3.frac (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687) (475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge60 : (q11EdgeS005G005082F01LogK : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082F01LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G005082F01LogK : Rat) = N3.frac (3) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (3 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G005082F01LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1243170014845 : Int) * 274877906944 - (310792503711 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G005082F01LogUp - q11EdgeS005G005082F01LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1243170014844 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (310792503711 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1243170014844 : Int) = (1 : Int) * 1099511627776 * (310792503711 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G005082F01LogUp - q11EdgeS005G005082F01LogDown) / q11EdgeS005G005082F01LogDown) = N3.frac (1) (1243170014844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (15679796422347258894551302830917889119059574406444660370325097803081081811774932727715929902786372283111010377638606833158955506521895345114316800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((33807595249177910001879075203566255953092642928327757561862687414609844496346425800027657423451760078299999899518216773444425122744 : Int) * 475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 - (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687 : Int) * 275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125) * (15679796422347258894551302830917889119059574406444660370325097803081081811774932727715929902786372283111010377638606833158955506521895345114316800000000000 : Int) = (1925455081716972378237148589733347596684959340457294557511733584988081973870009636481703413561450036592488310620699533119210005883497422086112094771150593 : Int) * 275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 * 475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) = N3.frac (1925455081716972378237148589733347596684959340457294557511733584988081973870009636481703413561450036592488310620699533119210005883497422086112094771150593) (15679796422347258894551302830917889119059574406444660370325097803081081811774932727715929902786372283111010377638606833158955506521895345114316800000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (3 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (2079441541679835928251 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G005082F01LogK : Rat) * L2.lo) = N3.frac (2079441541679835928251) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (15679796422347258894551302830917889119059574406444660370325097803081081811774932727715929902786372283111010377638606833158955506521895345114316800000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1925455081716972378237148589733347596684959340457294557511733584988081973870009636481703413561450036592488310620699533119210005883497422086112094771150593 : Int) * 1000000000000000000000 + (2079441541679835928251 : Int) * 15679796422347258894551302830917889119059574406444660370325097803081081811774932727715929902786372283111010377638606833158955506521895345114316800000000000) * (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 : Int) = (337213624291296212955293201590406313252810551431797830781020446007081226211858747600585296422845340344579664031310038842937838595223369454895258290302802269899257 : Int) * 15679796422347258894551302830917889119059574406444660370325097803081081811774932727715929902786372283111010377638606833158955506521895345114316800000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) + ((q11EdgeS005G005082F01LogK : Rat) * L2.lo)) = N3.frac (337213624291296212955293201590406313252810551431797830781020446007081226211858747600585296422845340344579664031310038842937838595223369454895258290302802269899257) (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((33807595249177910001879075203566255953092642928327757561862687414609844496346425800027657423451760078299999899518216773444425122744 : Int) * 475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 + (165395211410157463470257989990853570593581581178289144483563969881577352734787334132150751298075953884709718766717952362338783634888678687 : Int) * 275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125) * (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 : Int) = (385091016343396658864220332025187326742459747358590746779218270414323577818404364117396781905100551708414796726731184792129721853670667289166399484788787 : Int) * 275309570225613131234232611146733200262655764717043357165778601159220666702575108699080511712150676865436839169239665818123486328125 * 475145346131735118016706146391451185426047709286201829403790842517608539750755537203513027357162796457909405382988085853301682015815010458009600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) = N3.frac (385091016343396658864220332025187326742459747358590746779218270414323577818404364117396781905100551708414796726731184792129721853670667289166399484788787) (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1243170014844 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((385091016343396658864220332025187326742459747358590746779218270414323577818404364117396781905100551708414796726731184792129721853670667289166399484788787 : Int) * 1243170014844 + (1 : Int) * 3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000) * (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 : Int) = (385091016345919209478395956004278921794261142883637200367624823828384519348762722415711184573572436301640678589048656828365447024603594132619839484788787 : Int) * 3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 * 1243170014844 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) + ((q11EdgeS005G005082F01LogUp - q11EdgeS005G005082F01LogDown) / q11EdgeS005G005082F01LogDown)) = N3.frac (385091016345919209478395956004278921794261142883637200367624823828384519348762722415711184573572436301640678589048656828365447024603594132619839484788787) (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (3 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (1039720770839917964127 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G005082F01LogK : Rat) * L2.hi) = N3.frac (1039720770839917964127) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((385091016345919209478395956004278921794261142883637200367624823828384519348762722415711184573572436301640678589048656828365447024603594132619839484788787 : Int) * 500000000000000000000 + (1039720770839917964127 : Int) * 3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000) * (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 : Int) = (337213624291419490974842718968873977207595710440134208824805302036116134453897607649472950277745115179529496766006355911999852856672943371657601739251620903056903 : Int) * 3135959284469451778910260566183577823811914881288932074065019560616216362354986545543185980557274456622202075527721366631791101304379069022863360000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) + ((q11EdgeS005G005082F01LogUp - q11EdgeS005G005082F01LogDown) / q11EdgeS005G005082F01LogDown)) + ((q11EdgeS005G005082F01LogK : Rat) * L2.hi)) = N3.frac (337213624291419490974842718968873977207595710440134208824805302036116134453897607649472950277745115179529496766006355911999852856672943371657601739251620903056903) (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (2421388504984 : Int) * 153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 ≤ (337213624291296212955293201590406313252810551431797830781020446007081226211858747600585296422845340344579664031310038842937838595223369454895258290302802269899257 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (337213624291296212955293201590406313252810551431797830781020446007081226211858747600585296422845340344579664031310038842937838595223369454895258290302802269899257 : Int) * 1099511627776 < ((2421388504984 : Int)+1) * 153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) + ((q11EdgeS005G005082F01LogK : Rat) * L2.lo))) = N3.frac (2421388504984) 1099511627776 := root129_rdn_cert (2421388504984 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((2421388504986 : Int)-1) * 153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 < (337213624291419490974842718968873977207595710440134208824805302036116134453897607649472950277745115179529496766006355911999852856672943371657601739251620903056903 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (337213624291419490974842718968873977207595710440134208824805302036116134453897607649472950277745115179529496766006355911999852856672943371657601739251620903056903 : Int) * 1099511627776 ≤ (2421388504986 : Int) * 153123011936984950142102566708182510928316156312936136428956033233213689568114577419100877956898166827255960719127019855067924868377884229632000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) + ((q11EdgeS005G005082F01LogUp - q11EdgeS005G005082F01LogDown) / q11EdgeS005G005082F01LogDown)) + ((q11EdgeS005G005082F01LogK : Rat) * L2.hi))) = N3.frac (2421388504986) 1099511627776 := root129_rup_cert (2421388504986 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G005082F01LogPositive.lo = N3.frac (302673563123) (137438953472) := by simp only [q11EdgeS005G005082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G005082F01LogPositive.hi = N3.frac (1210694252493) (549755813888) := by simp only [q11EdgeS005G005082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (2421388504984 : Int) * 137438953472 = (302673563123 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) + ((q11EdgeS005G005082F01LogK : Rat) * L2.lo))) = q11EdgeS005G005082F01LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (2421388504986 : Int) * 549755813888 = (1210694252493 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F01LogY * q11EdgeS005G005082F01LogP6) / ((1 : Rat) - (q11EdgeS005G005082F01LogY ^ 2))))) + ((q11EdgeS005G005082F01LogUp - q11EdgeS005G005082F01LogDown) / q11EdgeS005G005082F01LogDown)) + ((q11EdgeS005G005082F01LogK : Rat) * L2.hi))) = q11EdgeS005G005082F01LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G005082F01LogValue : QI := ⟨((302673563123 : Rat) / 137438953472), ((1210694252493 : Rat) / 549755813888)⟩
theorem q11EdgeS005G005082F01LogValue_exact : logI q11EdgeS005G005082F01LogArgument = q11EdgeS005G005082F01LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082F01LogArgument q11EdgeS005G005082F01LogK q11EdgeS005G005082F01LogPositive q11EdgeS005G005082F01LogValue q11EdgeS005G005082F01LogK_exact q11EdgeS005G005082F01LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F01LogArgument = N3.frac (1148780598188817955672531309882508222866201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F01LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (1148780598188817955672531309882508222866201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082F01LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F01LogPositive.lo = N3.frac (302673563123) (137438953472) := by simp only [q11EdgeS005G005082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082F01LogPositive.hi = N3.frac (1210694252493) (549755813888) := by simp only [q11EdgeS005G005082F01LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082F01LogValue.lo = N3.frac (302673563123) (137438953472) := by simp only [q11EdgeS005G005082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082F01LogValue.hi = N3.frac (1210694252493) (549755813888) := by simp only [q11EdgeS005G005082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (302673563123 : Int) * 137438953472 = (302673563123 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082F01LogPositive.lo = q11EdgeS005G005082F01LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1210694252493 : Int) * 549755813888 = (1210694252493 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082F01LogPositive.hi = q11EdgeS005G005082F01LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082F01AtanMagnitude : Rat := ((992356051963256628101 : Rat) / 404981560470000000000)
def q11EdgeS005G005082F01AtanReduced : Rat := ((404981560470000000000 : Rat) / 992356051963256628101)
def q11EdgeS005G005082F01AtanRatio : Rat := ((-182392931023256628101 : Rat) / 2389693664396513256202)
def q11EdgeS005G005082F01AtanDown : Rat := ((-83920023505 : Rat) / 1099511627776)
def q11EdgeS005G005082F01AtanUp : Rat := ((-5245001469 : Rat) / 68719476736)
def q11EdgeS005G005082F01AtanIndex : Nat := 2
theorem q11EdgeS005G005082F01AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082F01AtanArgument = q11EdgeS005G005082F01AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082F01AtanArgument = N3.frac (992356051963256628101) (404981560470000000000) := by simp only [q11EdgeS005G005082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 404981560470000000000 ≤ (992356051963256628101 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082F01AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082F01AtanMagnitude = N3.frac (992356051963256628101) (404981560470000000000) := by simp only [q11EdgeS005G005082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (992356051963256628101 : Int) * 404981560470000000000 = (992356051963256628101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F01AtanArgument = q11EdgeS005G005082F01AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082F01AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082F01AtanMagnitude = q11EdgeS005G005082F01AtanReduced := by
  have hBridge1 : q11EdgeS005G005082F01AtanMagnitude = N3.frac (992356051963256628101) (404981560470000000000) := by simp only [q11EdgeS005G005082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 404981560470000000000 < (992356051963256628101 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 404981560470000000000 * (992356051963256628101 : Int) = (404981560470000000000 : Int) * 1 * (992356051963256628101 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G005082F01AtanMagnitude) = N3.frac (404981560470000000000) (992356051963256628101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G005082F01AtanReduced = N3.frac (404981560470000000000) (992356051963256628101) := by simp only [q11EdgeS005G005082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (404981560470000000000 : Int) * 992356051963256628101 = (404981560470000000000 : Int) * 992356051963256628101 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G005082F01AtanMagnitude) = q11EdgeS005G005082F01AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G005082F01AtanIndex_exact : atIdx q11EdgeS005G005082F01AtanReduced = q11EdgeS005G005082F01AtanIndex := by
  have hBridge1 : q11EdgeS005G005082F01AtanReduced = N3.frac (404981560470000000000) (992356051963256628101) := by simp only [q11EdgeS005G005082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (992356051963256628101 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 992356051963256628101 ≤ (404981560470000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F01AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (992356051963256628101 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 992356051963256628101 ≤ (404981560470000000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F01AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (992356051963256628101 : Int) := by decide +kernel
  have hInt35 : 0 < (8 : Int) := by decide +kernel
  have hInt36 : (404981560470000000000 : Int) * 8 < (5 : Int) * 992356051963256628101 := by decide +kernel
  have hBridge37 : q11EdgeS005G005082F01AtanReduced < ((5 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge33] using N3.lt hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_pos hBridge37, q11EdgeS005G005082F01AtanIndex]
theorem q11EdgeS005G005082F01AtanRatio_exact : (q11EdgeS005G005082F01AtanReduced - (q11EdgeS005G005082F01AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082F01AtanReduced * ((q11EdgeS005G005082F01AtanIndex : Rat) / 4)) = q11EdgeS005G005082F01AtanRatio := by
  have hBridge1 : q11EdgeS005G005082F01AtanReduced = N3.frac (404981560470000000000) (992356051963256628101) := by simp only [q11EdgeS005G005082F01AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge3 : (q11EdgeS005G005082F01AtanIndex : Rat) = (2 : Rat) := by simp only [q11EdgeS005G005082F01AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082F01AtanIndex : Rat) = N3.frac (2) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1984712103926513256202 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((404981560470000000000 : Int) * 2 - (1 : Int) * 992356051963256628101) * (1984712103926513256202 : Int) = (-182392931023256628101 : Int) * 992356051963256628101 * 2 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082F01AtanReduced - ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (-182392931023256628101) (1984712103926513256202) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (404981560470000000000 : Int) * (1 : Int) * (992356051963256628101 : Int) = (202490780235000000000 : Int) * 992356051963256628101 * 2 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F01AtanReduced * ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat))) = N3.frac (202490780235000000000) (992356051963256628101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 992356051963256628101 + (202490780235000000000 : Int) * 1) * (992356051963256628101 : Int) = (1194846832198256628101 : Int) * 1 * 992356051963256628101 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082F01AtanReduced * ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1194846832198256628101) (992356051963256628101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1984712103926513256202 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (992356051963256628101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2389693664396513256202 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1194846832198256628101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-182392931023256628101 : Int) * 992356051963256628101 * (2389693664396513256202 : Int) = (-182392931023256628101 : Int) * 1984712103926513256202 * (1194846832198256628101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082F01AtanReduced - ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F01AtanReduced * ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-182392931023256628101) (2389693664396513256202) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082F01AtanRatio = N3.frac (-182392931023256628101) (2389693664396513256202) := by simp only [q11EdgeS005G005082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (2389693664396513256202 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (2389693664396513256202 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-182392931023256628101 : Int) * 2389693664396513256202 = (-182392931023256628101 : Int) * 2389693664396513256202 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082F01AtanReduced - ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F01AtanReduced * ((q11EdgeS005G005082F01AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082F01AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082F01AtanDown_exact : rdn q11EdgeS005G005082F01AtanRatio = q11EdgeS005G005082F01AtanDown := by
  have hBridge1 : q11EdgeS005G005082F01AtanRatio = N3.frac (-182392931023256628101) (2389693664396513256202) := by simp only [q11EdgeS005G005082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2389693664396513256202 : Nat) := by decide +kernel
  have hInt3 : (-83920023505 : Int) * 2389693664396513256202 ≤ (-182392931023256628101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-182392931023256628101 : Int) * 1099511627776 < ((-83920023505 : Int)+1) * 2389693664396513256202 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082F01AtanRatio) = N3.frac (-83920023505) 1099511627776 := root129_rdn_cert (-83920023505 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-83920023505 : Int) * 1099511627776 = (-83920023505 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082F01AtanRatio) = q11EdgeS005G005082F01AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082F01AtanUp_exact : rup q11EdgeS005G005082F01AtanRatio = q11EdgeS005G005082F01AtanUp := by
  have hBridge1 : q11EdgeS005G005082F01AtanRatio = N3.frac (-182392931023256628101) (2389693664396513256202) := by simp only [q11EdgeS005G005082F01AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (2389693664396513256202 : Nat) := by decide +kernel
  have hInt3 : ((-83920023504 : Int)-1) * 2389693664396513256202 < (-182392931023256628101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-182392931023256628101 : Int) * 1099511627776 ≤ (-83920023504 : Int) * 2389693664396513256202 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082F01AtanRatio) = N3.frac (-83920023504) 1099511627776 := root129_rup_cert (-83920023504 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F01AtanUp = N3.frac (-5245001469) (68719476736) := by simp only [q11EdgeS005G005082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-83920023504 : Int) * 68719476736 = (-5245001469 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082F01AtanRatio) = q11EdgeS005G005082F01AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082F01AtanH0 : Rat := ((1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793 : Rat) / (693 * 2 ^ 400))
def q11EdgeS005G005082F01AtanH1 : Rat := ((491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591 : Rat) / (693 * 2 ^ 320))
def q11EdgeS005G005082F01AtanH2 : Rat := ((1219353090080589301213270237298020083178856086548995629051924562803633529893 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G005082F01AtanH3 : Rat := ((144036212982224828834430839769153704373110268435199 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G005082F01AtanH4 : Rat := ((13234800882655203149402711 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082F01AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F01AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F01AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F01AtanP1 : Rat := ((7042570345079752485025 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082F01AtanP2 : Rat := ((49597797065396743996960603626117662849250625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082F01AtanP3 : Rat := ((349295974794046682500282560001897079049047566702988484302784390625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082F01AtanP4 : Rat := ((2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082F01AtanP5 : Rat := ((17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082F01AtanP6 : Rat := ((122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082F01AtanH6_exact : hsum (-q11EdgeS005G005082F01AtanDown ^ 2) 6 0 = q11EdgeS005G005082F01AtanH6 := by
  have hBridge1 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge8 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (-7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082F01AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082F01AtanH5_exact : hsum (-q11EdgeS005G005082F01AtanDown ^ 2) 5 1 = q11EdgeS005G005082F01AtanH5 := by
  have hBridge1 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge8 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (-7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F01AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F01AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7042570345079752485025 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH6)) = q11EdgeS005G005082F01AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F01AtanDown ^ 2) 5 0 q11EdgeS005G005082F01AtanH6 q11EdgeS005G005082F01AtanH5 q11EdgeS005G005082F01AtanH6_exact hBridge33
private theorem root158SharedFracBridge_39211eb8597363cc : q11EdgeS005G005082F01AtanH4 = N3.frac (13234800882655203149402711) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanH4_exact : hsum (-q11EdgeS005G005082F01AtanDown ^ 2) 4 2 = q11EdgeS005G005082F01AtanH4 := by
  have hBridge1 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge8 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (-7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F01AtanH4 = N3.frac (13234800882655203149402711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39211eb8597363cc
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F01AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F01AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7042570345079752485025 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7042570345079752485025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH5) = N3.frac (-7042570345079752485025) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7042570345079752485025 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13234800882655203149402711 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH5)) = N3.frac (13234800882655203149402711) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13234800882655203149402711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13234800882655203149402711 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH5)) = q11EdgeS005G005082F01AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F01AtanDown ^ 2) 4 1 q11EdgeS005G005082F01AtanH5 q11EdgeS005G005082F01AtanH4 q11EdgeS005G005082F01AtanH5_exact hBridge33
private theorem root158SharedFracBridge_fedadd042a46a65f : q11EdgeS005G005082F01AtanH3 = N3.frac (144036212982224828834430839769153704373110268435199) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanH3_exact : hsum (-q11EdgeS005G005082F01AtanDown ^ 2) 3 3 = q11EdgeS005G005082F01AtanH3 := by
  have hBridge1 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge8 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (-7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F01AtanH3 = N3.frac (144036212982224828834430839769153704373110268435199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fedadd042a46a65f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F01AtanH4 = N3.frac (13234800882655203149402711) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_39211eb8597363cc
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7042570345079752485025 : Int) * (13234800882655203149402711 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-93207016219222866819136952822616367546721902775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH4) = N3.frac (-93207016219222866819136952822616367546721902775) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-93207016219222866819136952822616367546721902775 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144036212982224828834430839769153704373110268435199 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH4)) = N3.frac (144036212982224828834430839769153704373110268435199) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144036212982224828834430839769153704373110268435199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144036212982224828834430839769153704373110268435199 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH4)) = q11EdgeS005G005082F01AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F01AtanDown ^ 2) 3 2 q11EdgeS005G005082F01AtanH4 q11EdgeS005G005082F01AtanH3 q11EdgeS005G005082F01AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b44209844a8dfb85 : q11EdgeS005G005082F01AtanH2 = N3.frac (1219353090080589301213270237298020083178856086548995629051924562803633529893) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanH2_exact : hsum (-q11EdgeS005G005082F01AtanDown ^ 2) 2 4 = q11EdgeS005G005082F01AtanH2 := by
  have hBridge1 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge8 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (-7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F01AtanH2 = N3.frac (1219353090080589301213270237298020083178856086548995629051924562803633529893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b44209844a8dfb85
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F01AtanH3 = N3.frac (144036212982224828834430839769153704373110268435199) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_fedadd042a46a65f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7042570345079752485025 : Int) * (144036212982224828834430839769153704373110268435199 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1014385162166207837590986143364489657918050797161661785269706938430394975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH3) = N3.frac (-1014385162166207837590986143364489657918050797161661785269706938430394975) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1014385162166207837590986143364489657918050797161661785269706938430394975 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1219353090080589301213270237298020083178856086548995629051924562803633529893 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH3)) = N3.frac (1219353090080589301213270237298020083178856086548995629051924562803633529893) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1219353090080589301213270237298020083178856086548995629051924562803633529893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1219353090080589301213270237298020083178856086548995629051924562803633529893 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH3)) = q11EdgeS005G005082F01AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F01AtanDown ^ 2) 2 3 q11EdgeS005G005082F01AtanH3 q11EdgeS005G005082F01AtanH2 q11EdgeS005G005082F01AtanH3_exact hBridge33
private theorem root158SharedFracBridge_bc04de96f459a0bf : q11EdgeS005G005082F01AtanH1 = N3.frac (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591) (((693 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanH1_exact : hsum (-q11EdgeS005G005082F01AtanDown ^ 2) 1 5 = q11EdgeS005G005082F01AtanH1 := by
  have hBridge1 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge8 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (-7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F01AtanH1 = N3.frac (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc04de96f459a0bf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F01AtanH2 = N3.frac (1219353090080589301213270237298020083178856086548995629051924562803633529893) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b44209844a8dfb85
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7042570345079752485025 : Int) * (1219353090080589301213270237298020083178856086548995629051924562803633529893 : Int) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (-1717475982476583662381137833590867142788246749859716196226966653802542724902907855638675874470465 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH2) = N3.frac (-1717475982476583662381137833590867142788246749859716196226966653802542724902907855638675874470465) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 320 : Nat) : Int) + (-1717475982476583662381137833590867142788246749859716196226966653802542724902907855638675874470465 : Int) * 3) * (((693 * 2 ^ 320 : Nat) : Int) : Int) = (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591 : Int) * 3 * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH2)) = N3.frac (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591) (((693 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) = (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591 : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH2)) = q11EdgeS005G005082F01AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F01AtanDown ^ 2) 1 4 q11EdgeS005G005082F01AtanH2 q11EdgeS005G005082F01AtanH1 q11EdgeS005G005082F01AtanH2_exact hBridge33
private theorem root158SharedFracBridge_34a7ce7ba409cba3 : q11EdgeS005G005082F01AtanH0 = N3.frac (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793) (((693 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanH0_exact : hsum (-q11EdgeS005G005082F01AtanDown ^ 2) 0 6 = q11EdgeS005G005082F01AtanH0 := by
  have hBridge1 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge8 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (-7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F01AtanH0 = N3.frac (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34a7ce7ba409cba3
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F01AtanH1 = N3.frac (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591) (((693 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_bc04de96f459a0bf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7042570345079752485025 : Int) * (491695529315253645370868876291575671330436497914527073661539644753130213930425059199665566207878591 : Int) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (-3462800353563897419380601889911041276862881242379937672295031433352378702986535252372795421418945936890985878365745599775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH1) = N3.frac (-3462800353563897419380601889911041276862881242379937672295031433352378702986535252372795421418945936890985878365745599775) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 400 : Nat) : Int) + (-3462800353563897419380601889911041276862881242379937672295031433352378702986535252372795421418945936890985878365745599775 : Int) * 1) * (((693 * 2 ^ 400 : Nat) : Int) : Int) = (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793 : Int) * 1 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH1)) = N3.frac (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793) (((693 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) = (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793 : Int) * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F01AtanDown ^ 2)) * q11EdgeS005G005082F01AtanH1)) = q11EdgeS005G005082F01AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F01AtanDown ^ 2) 0 5 q11EdgeS005G005082F01AtanH1 q11EdgeS005G005082F01AtanH0 q11EdgeS005G005082F01AtanH1_exact hBridge33
theorem q11EdgeS005G005082F01AtanP0_exact : (q11EdgeS005G005082F01AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F01AtanP0 := by
  have hBridge1 : q11EdgeS005G005082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F01AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_3c0439cd1a17ce77 : q11EdgeS005G005082F01AtanP1 = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanP1_exact : (q11EdgeS005G005082F01AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F01AtanP1 := by
  have hBridge1 : q11EdgeS005G005082F01AtanP1 = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c0439cd1a17ce77
  have hBridge2 : q11EdgeS005G005082F01AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F01AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge10 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7042570345079752485025 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F01AtanP0 * (q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7042570345079752485025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7042570345079752485025 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F01AtanP0 * (q11EdgeS005G005082F01AtanDown ^ 2)) = q11EdgeS005G005082F01AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01AtanDown ^ 2) 0 q11EdgeS005G005082F01AtanP0 q11EdgeS005G005082F01AtanP1 q11EdgeS005G005082F01AtanP0_exact hBridge19
private theorem root158SharedFracBridge_d9843c847b59dc62 : q11EdgeS005G005082F01AtanP2 = N3.frac (49597797065396743996960603626117662849250625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanP2_exact : (q11EdgeS005G005082F01AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F01AtanP2 := by
  have hBridge1 : q11EdgeS005G005082F01AtanP2 = N3.frac (49597797065396743996960603626117662849250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9843c847b59dc62
  have hBridge2 : q11EdgeS005G005082F01AtanP1 = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_3c0439cd1a17ce77
  have hBridge3 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge10 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7042570345079752485025 : Int) * (7042570345079752485025 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (49597797065396743996960603626117662849250625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F01AtanP1 * (q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (49597797065396743996960603626117662849250625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (49597797065396743996960603626117662849250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (49597797065396743996960603626117662849250625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F01AtanP1 * (q11EdgeS005G005082F01AtanDown ^ 2)) = q11EdgeS005G005082F01AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01AtanDown ^ 2) 1 q11EdgeS005G005082F01AtanP1 q11EdgeS005G005082F01AtanP2 q11EdgeS005G005082F01AtanP1_exact hBridge19
private theorem root158SharedFracBridge_002941fc1ed7cc41 : q11EdgeS005G005082F01AtanP3 = N3.frac (349295974794046682500282560001897079049047566702988484302784390625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanP3_exact : (q11EdgeS005G005082F01AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F01AtanP3 := by
  have hBridge1 : q11EdgeS005G005082F01AtanP3 = N3.frac (349295974794046682500282560001897079049047566702988484302784390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_002941fc1ed7cc41
  have hBridge2 : q11EdgeS005G005082F01AtanP2 = N3.frac (49597797065396743996960603626117662849250625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_d9843c847b59dc62
  have hBridge3 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge10 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (49597797065396743996960603626117662849250625 : Int) * (7042570345079752485025 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (349295974794046682500282560001897079049047566702988484302784390625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F01AtanP2 * (q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (349295974794046682500282560001897079049047566702988484302784390625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (349295974794046682500282560001897079049047566702988484302784390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (349295974794046682500282560001897079049047566702988484302784390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F01AtanP2 * (q11EdgeS005G005082F01AtanDown ^ 2)) = q11EdgeS005G005082F01AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01AtanDown ^ 2) 2 q11EdgeS005G005082F01AtanP2 q11EdgeS005G005082F01AtanP3 q11EdgeS005G005082F01AtanP2_exact hBridge19
private theorem root158SharedFracBridge_a6a60a345d0f0311 : q11EdgeS005G005082F01AtanP4 = N3.frac (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanP4_exact : (q11EdgeS005G005082F01AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F01AtanP4 := by
  have hBridge1 : q11EdgeS005G005082F01AtanP4 = N3.frac (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6a60a345d0f0311
  have hBridge2 : q11EdgeS005G005082F01AtanP3 = N3.frac (349295974794046682500282560001897079049047566702988484302784390625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_002941fc1ed7cc41
  have hBridge3 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge10 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (349295974794046682500282560001897079049047566702988484302784390625 : Int) * (7042570345079752485025 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F01AtanP3 * (q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F01AtanP3 * (q11EdgeS005G005082F01AtanDown ^ 2)) = q11EdgeS005G005082F01AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01AtanDown ^ 2) 3 q11EdgeS005G005082F01AtanP3 q11EdgeS005G005082F01AtanP4 q11EdgeS005G005082F01AtanP3_exact hBridge19
private theorem root158SharedFracBridge_21d5315e5961cd85 : q11EdgeS005G005082F01AtanP5 = N3.frac (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanP5_exact : (q11EdgeS005G005082F01AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F01AtanP5 := by
  have hBridge1 : q11EdgeS005G005082F01AtanP5 = N3.frac (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21d5315e5961cd85
  have hBridge2 : q11EdgeS005G005082F01AtanP4 = N3.frac (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_a6a60a345d0f0311
  have hBridge3 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge10 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2459941473740277870721175396695298227077763154525326529731280128061626275304124062890625 : Int) * (7042570345079752485025 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F01AtanP4 * (q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F01AtanP4 * (q11EdgeS005G005082F01AtanDown ^ 2)) = q11EdgeS005G005082F01AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01AtanDown ^ 2) 4 q11EdgeS005G005082F01AtanP4 q11EdgeS005G005082F01AtanP5 q11EdgeS005G005082F01AtanP4_exact hBridge19
private theorem root158SharedFracBridge_f38fbce0af64ff74 : q11EdgeS005G005082F01AtanP6 = N3.frac (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanP6_exact : (q11EdgeS005G005082F01AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F01AtanP6 := by
  have hBridge1 : q11EdgeS005G005082F01AtanP6 = N3.frac (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f38fbce0af64ff74
  have hBridge2 : q11EdgeS005G005082F01AtanP5 = N3.frac (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_21d5315e5961cd85
  have hBridge3 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-83920023505 : Int) * (-83920023505 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7042570345079752485025 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F01AtanDown ^ 2) = (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanDown) := pow_two q11EdgeS005G005082F01AtanDown
  have hBridge10 : (q11EdgeS005G005082F01AtanDown ^ 2) = N3.frac (7042570345079752485025) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (17324310873595063609947541553933947721724271007336645525219052113820240674616944913312769285162051728525390625 : Int) * (7042570345079752485025 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F01AtanP5 * (q11EdgeS005G005082F01AtanDown ^ 2)) = N3.frac (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F01AtanP5 * (q11EdgeS005G005082F01AtanDown ^ 2)) = q11EdgeS005G005082F01AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F01AtanDown ^ 2) 5 q11EdgeS005G005082F01AtanP5 q11EdgeS005G005082F01AtanP6 q11EdgeS005G005082F01AtanP5_exact hBridge19
def q11EdgeS005G005082F01AtanSeries : QI := ⟨((-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045 : Rat) / (9009 * 2 ^ 520)), ((-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211 : Rat) / (9009 * 2 ^ 520))⟩
def q11EdgeS005G005082F01AtanShifted : QI := ⟨((5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463 : Rat) / (4295825958251953125 * 2 ^ 520)), ((1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781 : Rat) / (859165191650390625 * 2 ^ 520))⟩
def q11EdgeS005G005082F01AtanPositive : QI := ⟨((3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651 : Rat) / (859165191650390625 * 2 ^ 520)), ((17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G005082F01AtanValue : QI := ⟨((1301080521547 : Rat) / 1099511627776), ((1301080521549 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1d13c7cfcae5ee22 : q11EdgeS005G005082F01AtanSeries.lo = N3.frac (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32e8aa6c851dbeb3 : q11EdgeS005G005082F01AtanSeries.hi = N3.frac (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211) (((9009 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanSeries_exact : atser q11EdgeS005G005082F01AtanRatio = q11EdgeS005G005082F01AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082F01AtanRatio q11EdgeS005G005082F01AtanDown q11EdgeS005G005082F01AtanUp q11EdgeS005G005082F01AtanH0 q11EdgeS005G005082F01AtanP6 q11EdgeS005G005082F01AtanSeries
    q11EdgeS005G005082F01AtanDown_exact q11EdgeS005G005082F01AtanUp_exact q11EdgeS005G005082F01AtanH0_exact q11EdgeS005G005082F01AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F01AtanDown = N3.frac (-83920023505) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F01AtanUp = N3.frac (-5245001469) (68719476736) := by simp only [q11EdgeS005G005082F01AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F01AtanH0 = N3.frac (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793) (((693 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_34a7ce7ba409cba3
  have hBridge7 : q11EdgeS005G005082F01AtanP6 = N3.frac (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_f38fbce0af64ff74
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-83920023505 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F01AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((693 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt14 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt15 : (-83920023505 : Int) * (1786036365160663755212171384308176187633623233188271956719351902649316423354684412625971434401716571248189912298748267309793 : Int) * (((693 * 2 ^ 440 : Nat) : Int) : Int) = (-149884213745067665438806988833230533829894952057473878698220354358697106020107646859428641548450620271496104628814843174715851676684465 : Int) * 1099511627776 * ((693 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanH0) = N3.frac (-149884213745067665438806988833230533829894952057473878698220354358697106020107646859428641548450620271496104628814843174715851676684465) (((693 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082F01AtanDown) = N3.frac (83920023505) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-83920023505) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (83920023505 : Int) * (122007678007323295361320038131856702062611345658528284998376303533183757349372233820939388474319340578225073080343512206152587890625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10238887206165042508856035067852910726386126109343373380771078279339795464243534359247589441945205150200748424082770297814579581397828369140625 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082F01AtanDown) * q11EdgeS005G005082F01AtanP6) = N3.frac (10238887206165042508856035067852910726386126109343373380771078279339795464243534359247589441945205150200748424082770297814579581397828369140625) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (10238887206165042508856035067852910726386126109343373380771078279339795464243534359247589441945205150200748424082770297814579581397828369140625 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (10238887206165042508856035067852910726386126109343373380771078279339795464243534359247589441945205150200748424082770297814579581397828369140625 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082F01AtanDown) * q11EdgeS005G005082F01AtanP6) / (13 : Rat)) = N3.frac (10238887206165042508856035067852910726386126109343373380771078279339795464243534359247589441945205150200748424082770297814579581397828369140625) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt33 : ((-149884213745067665438806988833230533829894952057473878698220354358697106020107646859428641548450620271496104628814843174715851676684465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (10238887206165042508856035067852910726386126109343373380771078279339795464243534359247589441945205150200748424082770297814579581397828369140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanH0) - (((-q11EdgeS005G005082F01AtanDown) * q11EdgeS005G005082F01AtanP6) / (13 : Rat))) = N3.frac (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((693 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt38 : ((-149884213745067665438806988833230533829894952057473878698220354358697106020107646859428641548450620271496104628814843174715851676684465 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (10238887206165042508856035067852910726386126109343373380771078279339795464243534359247589441945205150200748424082770297814579581397828369140625 : Int) * ((693 * 2 ^ 440 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2355585647337645442657521925290512851019005200508138437327481956919529258960383360677985620833872417267722489528814322367802083629971585035911924022751289372795 : Int) * ((693 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanH0) + (((-q11EdgeS005G005082F01AtanDown) * q11EdgeS005G005082F01AtanP6) / (13 : Rat))) = N3.frac (-2355585647337645442657521925290512851019005200508138437327481956919529258960383360677985620833872417267722489528814322367802083629971585035911924022751289372795) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-5245001469 : Int) * 1099511627776 - (-83920023505 : Int) * 68719476736) * (1099511627776 : Int) = (1 : Int) * 68719476736 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082F01AtanUp - q11EdgeS005G005082F01AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt48 : ((-2355585647337645442657521925290512851019005200508138437327481956919529258960383360677985620833872417267722489528814322367802083629971585035911924022751289372795 : Int) * 1099511627776 + (1 : Int) * ((9009 * 2 ^ 520 : Nat) : Int)) * (((9009 * 2 ^ 520 : Nat) : Int) : Int) = (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanH0) + (((-q11EdgeS005G005082F01AtanDown) * q11EdgeS005G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F01AtanUp - q11EdgeS005G005082F01AtanDown)) = N3.frac (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211) (((9009 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082F01AtanSeries.lo = N3.frac (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d13c7cfcae5ee22
  have hBridge53 : q11EdgeS005G005082F01AtanSeries.hi = N3.frac (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32e8aa6c851dbeb3
  have hInt54 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt55 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt56 : (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanH0) - (((-q11EdgeS005G005082F01AtanDown) * q11EdgeS005G005082F01AtanP6) / (13 : Rat))) = q11EdgeS005G005082F01AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt59 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt60 : (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) = (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082F01AtanDown * q11EdgeS005G005082F01AtanH0) + (((-q11EdgeS005G005082F01AtanDown) * q11EdgeS005G005082F01AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F01AtanUp - q11EdgeS005G005082F01AtanDown)) = q11EdgeS005G005082F01AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_4bb63a47a94bb231 : q11EdgeS005G005082F01AtanShifted.lo = N3.frac (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6a824394a8bd247a : q11EdgeS005G005082F01AtanShifted.hi = N3.frac (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanShifted_exact : atanS q11EdgeS005G005082F01AtanReduced = q11EdgeS005G005082F01AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082F01AtanReduced q11EdgeS005G005082F01AtanRatio q11EdgeS005G005082F01AtanIndex q11EdgeS005G005082F01AtanSeries q11EdgeS005G005082F01AtanShifted
    q11EdgeS005G005082F01AtanIndex_exact q11EdgeS005G005082F01AtanRatio_exact q11EdgeS005G005082F01AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 2).lo = N3.frac (463647609000806116214) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 2).hi = N3.frac (463647609000806116215) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F01AtanSeries.lo = N3.frac (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1d13c7cfcae5ee22
  have hBridge9 : q11EdgeS005G005082F01AtanSeries.hi = N3.frac (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211) (((9009 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32e8aa6c851dbeb3
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((463647609000806116214 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2355585647337659633755189670039430125483609244642405208498269506835035007674878525634499062372494334426689025583152500605117862349604356043211741412870918279045 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 2).lo + q11EdgeS005G005082F01AtanSeries.lo) = N3.frac (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((9009 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9009 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 9008)
  have hInt17 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt18 : ((463647609000806116215 : Int) * ((9009 * 2 ^ 520 : Nat) : Int) + (-2355585647309521609967725151277996041575798565259649316660213231821439113911118386682958352362208579585223490360635441545329331364306494223017215860426921177211 : Int) * 1000000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781 : Int) * 1000000000000000000000 * ((9009 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 2).hi + q11EdgeS005G005082F01AtanSeries.hi) = N3.frac (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082F01AtanShifted.lo = N3.frac (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bb63a47a94bb231
  have hBridge21 : q11EdgeS005G005082F01AtanShifted.hi = N3.frac (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a824394a8bd247a
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 2).lo + q11EdgeS005G005082F01AtanSeries.lo) = q11EdgeS005G005082F01AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt27 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt28 : (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 2).hi + q11EdgeS005G005082F01AtanSeries.hi) = q11EdgeS005G005082F01AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082F01AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_0211ac6ad4b71a10 : q11EdgeS005G005082F01AtanPositive.lo = N3.frac (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_861662a5e8d23c83 : q11EdgeS005G005082F01AtanPositive.hi = N3.frac (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F01AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F01AtanPositive_exact : atanP q11EdgeS005G005082F01AtanMagnitude = q11EdgeS005G005082F01AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082F01AtanMagnitude q11EdgeS005G005082F01AtanReduced q11EdgeS005G005082F01AtanShifted q11EdgeS005G005082F01AtanPositive
    q11EdgeS005G005082F01AtanReduced_exact q11EdgeS005G005082F01AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F01AtanMagnitude = N3.frac (992356051963256628101) (404981560470000000000) := by simp only [q11EdgeS005G005082F01AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 404981560470000000000 < (992356051963256628101 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G005082F01AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hInt9 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) * 1 * (2 : Int) = (1 : Int) * 1 * (2 : Int) := by decide +kernel
  have hBridge14 : ((1 : Rat) / (2 : Rat)) = N3.frac (1) (2) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt9 hInt12 hInt10 hInt11 hInt13)
  have hInt15 : 0 < (1 : Int) := by decide +kernel
  have hInt16 : 0 < (2 : Int) := by decide +kernel
  have hInt17 : (0 : Int) * 2 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge18 : (0 : Rat) ≤ ((1 : Rat) / (2 : Rat)) := by simpa only [hBridge1, hBridge14] using N3.le hInt15 hInt16 hInt17
  have hInt19 : (10 : Nat) ^ 20 = 100000000000000000000 := by decide +kernel
  have hBridge20 : (10 : Rat) ^ 20 = 100000000000000000000 := by exact_mod_cast hInt19
  have hBridge21 : PI.lo = N3.frac (314159265358979323846) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : PI.hi = N3.frac (314159265358979323847) (100000000000000000000) := by simp only [PI, hBridge20, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge23 : q11EdgeS005G005082F01AtanShifted.lo = N3.frac (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_4bb63a47a94bb231
  have hBridge24 : q11EdgeS005G005082F01AtanShifted.hi = N3.frac (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6a824394a8bd247a
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt32 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt33 : ((157079632679489661923 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) - (1142649532371448162642287079767931001959974542793530302249831316359866111312773088392878499220538555829005744014394347240782635359996159892469994557630872459939194859476657781 : Int) * 100000000000000000000) * (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) = (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651 : Int) * 100000000000000000000 * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F01AtanShifted.hi) = N3.frac (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (5713247661843823557896423897612518199798048024325595032946560276751774913014719982024701911309649405785228569618463082037365514913784287552282060902230633011648307885774913463 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F01AtanShifted.lo) = N3.frac (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G005082F01AtanPositive.lo = N3.frac (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0211ac6ad4b71a10
  have hBridge46 : q11EdgeS005G005082F01AtanPositive.hi = N3.frac (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_861662a5e8d23c83
  have hInt47 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt48 : (((859165191650390625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt49 : (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) = (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F01AtanShifted.hi) = q11EdgeS005G005082F01AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F01AtanShifted.lo) = q11EdgeS005G005082F01AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G005082F01AtanValue_exact : atanI q11EdgeS005G005082F01AtanArgument = q11EdgeS005G005082F01AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082F01AtanArgument q11EdgeS005G005082F01AtanMagnitude q11EdgeS005G005082F01AtanPositive q11EdgeS005G005082F01AtanValue
    q11EdgeS005G005082F01AtanMagnitude_exact q11EdgeS005G005082F01AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F01AtanArgument = N3.frac (992356051963256628101) (404981560470000000000) := by simp only [q11EdgeS005G005082F01AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 404981560470000000000 ≤ (992356051963256628101 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082F01AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F01AtanPositive.lo = N3.frac (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651) (((859165191650390625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0211ac6ad4b71a10
  have hBridge10 : q11EdgeS005G005082F01AtanPositive.hi = N3.frac (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_861662a5e8d23c83
  have hInt11 : 0 < ((859165191650390625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 859165191650390625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 859165191650390624)
  have hInt12 : (1301080521547 : Int) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) ≤ (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2495314566600887930306403388823401789901487733042588291584529302737256786245242652051128685505762499763278301577067881846240566028314794491407801926829945274081172486331826176 rfl
  have hInt13 : (3489625063320651223352306645805148689425912019992855009327725148974657319524167242128842690319438914468329621185176271641263207731950259188950759838092116368757789086952544651 : Int) * 1099511627776 < ((1301080521547 : Int)+1) * ((859165191650390625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 453683032052746280388479209048582286330485086237608777260967890780550150935728654443209340670644555413955512153450986125963260393873356110335868578438893125918827513668173823 rfl
  have hBridge14 : (rdn q11EdgeS005G005082F01AtanPositive.lo) = N3.frac (1301080521547) 1099511627776 := root129_rdn_cert (1301080521547 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1301080521549 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 12484013152492180710547531849191673438357120948539847641100045169962821664730839931903293267859229852337132856523884363943764462012740477633554559790016238205000089241839992831 rfl
  have hInt17 : (17448125316616673372150269670219221112398756854553131126847021370402847167891119100421849209819762228363806707033800188752294545889210779554126806736939014896880203609002819657 : Int) * 1099511627776 ≤ (1301080521549 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 2260974840775990342926881140168246942802743147861137703127440797626213021174016600568396863022805423549036212128709975917254670098200275375163792736327953794999910758160007168 rfl
  have hBridge18 : (rup q11EdgeS005G005082F01AtanPositive.hi) = N3.frac (1301080521549) 1099511627776 := root129_rup_cert (1301080521549 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082F01AtanValue.lo = N3.frac (1301080521547) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082F01AtanValue.hi = N3.frac (1301080521549) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1301080521547 : Int) * 1099511627776 = (1301080521547 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082F01AtanPositive.lo) = q11EdgeS005G005082F01AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1301080521549 : Int) * 1099511627776 = (1301080521549 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082F01AtanPositive.hi) = q11EdgeS005G005082F01AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082F01 : EV := ⟨⟨((1788130322637 : Rat) / 1099511627776), ((1788130322643 : Rat) / 1099511627776)⟩, ⟨((302673563123 : Rat) / 274877906944), ((1210694252493 : Rat) / 1099511627776)⟩, ⟨((1301080521547 : Rat) / 1099511627776), ((1301080521549 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082F01AtU_exact : edge q11EdgeS005G005082F01U q11EdgeS005G005082Y = q11EdgeS005G005082F01 := by
  refine q11Edge082_exact q11EdgeS005G005082F01U q11EdgeS005G005082Y q11EdgeS005G005082F01LogArgument q11EdgeS005G005082F01AtanArgument q11EdgeS005G005082F01LogValue q11EdgeS005G005082F01AtanValue q11EdgeS005G005082F01
    q11EdgeS005G005082F01LogArgument_exact q11EdgeS005G005082F01AtanArgument_exact q11EdgeS005G005082F01LogValue_exact q11EdgeS005G005082F01AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F01U = N3.frac (992356051963256628101) (356375797868763245000) := by simp only [q11EdgeS005G005082F01U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (356375797868763245000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (992356051963256628101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082F01U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082F01LogValue.lo = N3.frac (302673563123) (137438953472) := by simp only [q11EdgeS005G005082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082F01LogValue.hi = N3.frac (1210694252493) (549755813888) := by simp only [q11EdgeS005G005082F01LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (302673563123 : Int) * (274877906944 : Int) = (302673563123 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.lo) = N3.frac (302673563123) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (1210694252493 : Int) * (1099511627776 : Int) = (1210694252493 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.hi) = N3.frac (1210694252493) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082F01AtanValue.lo = N3.frac (1301080521547) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082F01AtanValue.hi = N3.frac (1301080521549) (1099511627776) := by simp only [q11EdgeS005G005082F01AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((302673563123 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (27795656179 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.lo) - (1 : Rat)) = N3.frac (27795656179) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (992356051963256628101 : Int) * (27795656179 : Int) * (97959833403663656783477473280000 : Int) = (27583187627520539175838265686079 : Int) * 356375797868763245000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.lo) - (1 : Rat))) = N3.frac (27583187627520539175838265686079) (97959833403663656783477473280000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (1301080521547 : Int) * (612248958772897854896734208 : Int) = (823302531114414872573578125 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.lo) = N3.frac (823302531114414872573578125) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (97959833403663656783477473280000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((27583187627520539175838265686079 : Int) * 612248958772897854896734208 + (823302531114414872573578125 : Int) * 97959833403663656783477473280000) * (97959833403663656783477473280000 : Int) = (159311592605826918787610765686079 : Int) * 97959833403663656783477473280000 * 612248958772897854896734208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.lo)) = N3.frac (159311592605826918787610765686079) (97959833403663656783477473280000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((1210694252493 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (111182624717 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.hi) - (1 : Rat)) = N3.frac (111182624717) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (391839333614654627133909893120000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (992356051963256628101 : Int) * (111182624717 : Int) * (391839333614654627133909893120000 : Int) = (110332750511074512755316319372417 : Int) * 356375797868763245000 * 1099511627776 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.hi) - (1 : Rat))) = N3.frac (110332750511074512755316319372417) (391839333614654627133909893120000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (1301080521549 : Int) * (612248958772897854896734208 : Int) = (823302531115680439950046875 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.hi) = N3.frac (823302531115680439950046875) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (391839333614654627133909893120000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (391839333614654627133909893120000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((110332750511074512755316319372417 : Int) * 612248958772897854896734208 + (823302531115680439950046875 : Int) * 391839333614654627133909893120000) * (391839333614654627133909893120000 : Int) = (637246370425109994323346319372417 : Int) * 391839333614654627133909893120000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.hi)) = N3.frac (637246370425109994323346319372417) (391839333614654627133909893120000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (97959833403663656783477473280000 : Nat) := by decide +kernel
  have hInt79 : (1788130322637 : Int) * 97959833403663656783477473280000 ≤ (159311592605826918787610765686079 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (159311592605826918787610765686079 : Int) * 1099511627776 < ((1788130322637 : Int)+1) * 97959833403663656783477473280000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.lo))) = N3.frac (1788130322637) 1099511627776 := root129_rdn_cert (1788130322637 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (391839333614654627133909893120000 : Nat) := by decide +kernel
  have hInt83 : ((1788130322643 : Int)-1) * 391839333614654627133909893120000 < (637246370425109994323346319372417 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (637246370425109994323346319372417 : Int) * 1099511627776 ≤ (1788130322643 : Int) * 391839333614654627133909893120000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.hi))) = N3.frac (1788130322643) 1099511627776 := root129_rup_cert (1788130322643 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082F01.g.lo = N3.frac (1788130322637) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1788130322637 : Int) * 1099511627776 = (1788130322637 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.lo))) = q11EdgeS005G005082F01.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082F01.g.hi = N3.frac (1788130322643) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (1788130322643 : Int) * 1099511627776 = (1788130322643 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082F01U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F01AtanValue.hi))) = q11EdgeS005G005082F01.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082F01.l.lo = N3.frac (302673563123) (274877906944) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (302673563123 : Int) * 274877906944 = (302673563123 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.lo) = q11EdgeS005G005082F01.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082F01.l.hi = N3.frac (1210694252493) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1210694252493 : Int) * 1099511627776 = (1210694252493 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F01LogValue.hi) = q11EdgeS005G005082F01.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082F01.a.lo = N3.frac (1301080521547) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1301080521547 : Int) * 1099511627776 = (1301080521547 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082F01AtanValue.lo = q11EdgeS005G005082F01.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082F01.a.hi = N3.frac (1301080521549) (1099511627776) := by simp only [q11EdgeS005G005082F01, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1301080521549 : Int) * 1099511627776 = (1301080521549 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082F01AtanValue.hi = q11EdgeS005G005082F01.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082F01_exact : edge (q11EdgeS005G005082X + frequencyEdge 1) q11EdgeS005G005082Y = q11EdgeS005G005082F01 := by
  rw [q11EdgeS005G005082F01U_exact]
  exact q11EdgeS005G005082F01AtU_exact

end Li2Lean.P0.Q11Data
end
