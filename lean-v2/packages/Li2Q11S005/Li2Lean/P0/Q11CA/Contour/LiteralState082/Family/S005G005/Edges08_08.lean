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

def q11EdgeS005G005082P08U : Rat := ((12322607824157704351 : Rat) / 356375797868763245000)
def q11EdgeS005G005082P08LogArgument : Rat := ((164161910984304259293615047755110324331201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082P08AtanArgument : Rat := ((12322607824157704351 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082P08U_exact : q11EdgeS005G005082X - pinnedEdge 8 = q11EdgeS005G005082P08U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (40 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (12322607824157704351 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 8) = N3.frac (12322607824157704351) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P08U = N3.frac (12322607824157704351) (356375797868763245000) := by simp only [q11EdgeS005G005082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (12322607824157704351 : Int) * 356375797868763245000 = (12322607824157704351 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 8) = q11EdgeS005G005082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P08LogArgument_exact : q11EdgeS005G005082P08U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P08LogArgument := by
  have hBridge1 : q11EdgeS005G005082P08U = N3.frac (12322607824157704351) (356375797868763245000) := by simp only [q11EdgeS005G005082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (12322607824157704351 : Int) * (12322607824157704351 : Int) * (127003709306597597437112105862930025000000 : Int) = (151846663587992672715047755110324331201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08U * q11EdgeS005G005082P08U) = N3.frac (151846663587992672715047755110324331201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08U ^ 2) = (q11EdgeS005G005082P08U * q11EdgeS005G005082P08U) := pow_two q11EdgeS005G005082P08U
  have hBridge8 : (q11EdgeS005G005082P08U ^ 2) = N3.frac (151846663587992672715047755110324331201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((151846663587992672715047755110324331201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (164161910984304259293615047755110324331201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P08U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P08LogArgument = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (164161910984304259293615047755110324331201 : Int) * 127003709306597597437112105862930025000000 = (164161910984304259293615047755110324331201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P08U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P08AtanArgument_exact : q11EdgeS005G005082P08U / q11EdgeS005G005082Y = q11EdgeS005G005082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P08U = N3.frac (12322607824157704351) (356375797868763245000) := by simp only [q11EdgeS005G005082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (12322607824157704351 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (12322607824157704351 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P08U / q11EdgeS005G005082Y) = N3.frac (12322607824157704351) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P08AtanArgument = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (12322607824157704351 : Int) * 404981560470000000000 = (12322607824157704351 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P08U / q11EdgeS005G005082Y) = q11EdgeS005G005082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P08LogK : Int := 0
def q11EdgeS005G005082P08LogDown : Rat := ((355300508447 : Rat) / 274877906944)
def q11EdgeS005G005082P08LogUp : Rat := ((1421202033789 : Rat) / 1099511627776)
def q11EdgeS005G005082P08LogY : Rat := ((80422601503 : Rat) / 630178415391)
theorem q11EdgeS005G005082P08LogK_exact : logRed q11EdgeS005G005082P08LogArgument = q11EdgeS005G005082P08LogK := by
  have hBridge1 : q11EdgeS005G005082P08LogArgument = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (39031369002174160410649375442152841108801 : Int) * 164161910984304259293615047755110324331201 + (-50450999885856024309147658783789901934784 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P08LogArgument.num = (164161910984304259293615047755110324331201 : Int) ∧ q11EdgeS005G005082P08LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (39031369002174160410649375442152841108801) (-50450999885856024309147658783789901934784) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 136 ≤ 164161910984304259293615047755110324331201 := by decide +kernel
  have hInt6 : (164161910984304259293615047755110324331201 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 164161910984304259293615047755110324331201 = 136 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (164161910984304259293615047755110324331201 : Int) * 1 * (127003709306597597437112105862930025000000 : Int) = (164161910984304259293615047755110324331201 : Int) * 127003709306597597437112105862930025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P08LogArgument / pow2z (0 : Int)) = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (164161910984304259293615047755110324331201 : Int) * 3 ≤ (4 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P08LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 127003709306597597437112105862930025000000 ≤ (164161910984304259293615047755110324331201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (136 : Int) - 136 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 164161910984304259293615047755110324331201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P08LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G005082P08LogDown_exact : rdn (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK) = q11EdgeS005G005082P08LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogArgument = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (164161910984304259293615047755110324331201 : Int) * 1 * (127003709306597597437112105862930025000000 : Int) = (164161910984304259293615047755110324331201 : Int) * 127003709306597597437112105862930025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK) = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (127003709306597597437112105862930025000000 : Nat) := by decide +kernel
  have hInt17 : (1421202033788 : Int) * 127003709306597597437112105862930025000000 ≤ (164161910984304259293615047755110324331201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (164161910984304259293615047755110324331201 : Int) * 1099511627776 < ((1421202033788 : Int)+1) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK)) = N3.frac (1421202033788) 1099511627776 := root129_rdn_cert (1421202033788 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P08LogDown = N3.frac (355300508447) (274877906944) := by simp only [q11EdgeS005G005082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1421202033788 : Int) * 274877906944 = (355300508447 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK)) = q11EdgeS005G005082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P08LogUp_exact : rup (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK) = q11EdgeS005G005082P08LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P08LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G005082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P08LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogArgument = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (164161910984304259293615047755110324331201 : Int) * 1 * (127003709306597597437112105862930025000000 : Int) = (164161910984304259293615047755110324331201 : Int) * 127003709306597597437112105862930025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK) = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (127003709306597597437112105862930025000000 : Nat) := by decide +kernel
  have hInt17 : ((1421202033789 : Int)-1) * 127003709306597597437112105862930025000000 < (164161910984304259293615047755110324331201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (164161910984304259293615047755110324331201 : Int) * 1099511627776 ≤ (1421202033789 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK)) = N3.frac (1421202033789) 1099511627776 := root129_rup_cert (1421202033789 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P08LogUp = N3.frac (1421202033789) (1099511627776) := by simp only [q11EdgeS005G005082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1421202033789 : Int) * 1099511627776 = (1421202033789 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P08LogArgument / pow2z q11EdgeS005G005082P08LogK)) = q11EdgeS005G005082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P08LogY_exact : logCoordinate q11EdgeS005G005082P08LogDown = q11EdgeS005G005082P08LogY := by
  have hBridge1 : q11EdgeS005G005082P08LogDown = N3.frac (355300508447) (274877906944) := by simp only [q11EdgeS005G005082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((355300508447 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (80422601503 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P08LogDown - (1 : Rat)) = N3.frac (80422601503) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((355300508447 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (630178415391 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P08LogDown + (1 : Rat)) = N3.frac (630178415391) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (80422601503 : Int) * 274877906944 * (630178415391 : Int) = (80422601503 : Int) * 274877906944 * (630178415391 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P08LogDown - (1 : Rat)) / (q11EdgeS005G005082P08LogDown + (1 : Rat))) = N3.frac (80422601503) (630178415391) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P08LogDown = ((q11EdgeS005G005082P08LogDown - (1 : Rat)) / (q11EdgeS005G005082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P08LogDown = N3.frac (80422601503) (630178415391) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (80422601503 : Int) * 630178415391 = (80422601503 : Int) * 630178415391 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P08LogDown = q11EdgeS005G005082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P08LogH0 : Rat := ((182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492 : Rat) / 181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685)
def q11EdgeS005G005082P08LogH1 : Rat := ((153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423 : Rat) / 455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885)
def q11EdgeS005G005082P08LogH2 : Rat := ((232348445060835253248664429418256738059248971251266393633147130762797792 : Rat) / 1148213312163237586757963453476341924526754215834879216834363125063737085)
def q11EdgeS005G005082P08LogH3 : Rat := ((83669401960220916907619863424631435594285131675 : Rat) / 578263160758266334648907601006098555050393687257)
def q11EdgeS005G005082P08LogH4 : Rat := ((163947531146830453453436 : Rat) / 1456124395823943067503897)
def q11EdgeS005G005082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P08LogP1 : Rat := ((6467794832510337859009 : Rat) / 397124835224711745682881)
def q11EdgeS005G005082P08LogP2 : Rat := ((41832369995447429358405154413313889962462081 : Rat) / 157708134752254454904247527547117787741016460161)
def q11EdgeS005G005082P08LogP3 : Rat := ((270563186488215389272726905652374826515109579575889705795886737729 : Rat) / 62629817027085686550434370189618650428732048136447957281874352276203841)
def q11EdgeS005G005082P08LogP4 : Rat := ((1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561 : Rat) / 24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921)
def q11EdgeS005G005082P08LogP5 : Rat := ((11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049 : Rat) / 9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401)
def q11EdgeS005G005082P08LogP6 : Rat := ((73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441 : Rat) / 3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281)
theorem q11EdgeS005G005082P08LogH6_exact : hsum (q11EdgeS005G005082P08LogY ^ 2) 6 0 = q11EdgeS005G005082P08LogH6 := by
  have hBridge1 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge8 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P08LogH5_exact : hsum (q11EdgeS005G005082P08LogY ^ 2) 5 1 = q11EdgeS005G005082P08LogH5 := by
  have hBridge1 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge8 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6467794832510337859009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 397124835224711745682881 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH6)) = q11EdgeS005G005082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 5 0 q11EdgeS005G005082P08LogH6 q11EdgeS005G005082P08LogH5 q11EdgeS005G005082P08LogH6_exact hBridge32
theorem q11EdgeS005G005082P08LogH4_exact : hsum (q11EdgeS005G005082P08LogY ^ 2) 4 2 = q11EdgeS005G005082P08LogH4 := by
  have hBridge1 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge8 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogH4 = N3.frac (163947531146830453453436) (1456124395823943067503897) := by simp only [q11EdgeS005G005082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4368373187471829202511691 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6467794832510337859009 : Int) * (1 : Int) * (4368373187471829202511691 : Int) = (6467794832510337859009 : Int) * 397124835224711745682881 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH5) = N3.frac (6467794832510337859009) (4368373187471829202511691) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4368373187471829202511691 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1456124395823943067503897 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4368373187471829202511691 + (6467794832510337859009 : Int) * 9) * (1456124395823943067503897 : Int) = (163947531146830453453436 : Int) * 9 * 4368373187471829202511691 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH5)) = N3.frac (163947531146830453453436) (1456124395823943067503897) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1456124395823943067503897 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1456124395823943067503897 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (163947531146830453453436 : Int) * 1456124395823943067503897 = (163947531146830453453436 : Int) * 1456124395823943067503897 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH5)) = q11EdgeS005G005082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 4 1 q11EdgeS005G005082P08LogH5 q11EdgeS005G005082P08LogH4 q11EdgeS005G005082P08LogH5_exact hBridge32
theorem q11EdgeS005G005082P08LogH3_exact : hsum (q11EdgeS005G005082P08LogY ^ 2) 3 3 = q11EdgeS005G005082P08LogH3 := by
  have hBridge1 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge8 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogH3 = N3.frac (83669401960220916907619863424631435594285131675) (578263160758266334648907601006098555050393687257) := by simp only [q11EdgeS005G005082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P08LogH4 = N3.frac (163947531146830453453436) (1456124395823943067503897) := by simp only [q11EdgeS005G005082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1456124395823943067503897 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (578263160758266334648907601006098555050393687257 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6467794832510337859009 : Int) * (163947531146830453453436 : Int) * (578263160758266334648907601006098555050393687257 : Int) = (1060378994754297672061634709474499158514604924 : Int) * 397124835224711745682881 * 1456124395823943067503897 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH4) = N3.frac (1060378994754297672061634709474499158514604924) (578263160758266334648907601006098555050393687257) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (578263160758266334648907601006098555050393687257 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (578263160758266334648907601006098555050393687257 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 578263160758266334648907601006098555050393687257 + (1060378994754297672061634709474499158514604924 : Int) * 7) * (578263160758266334648907601006098555050393687257 : Int) = (83669401960220916907619863424631435594285131675 : Int) * 7 * 578263160758266334648907601006098555050393687257 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH4)) = N3.frac (83669401960220916907619863424631435594285131675) (578263160758266334648907601006098555050393687257) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (578263160758266334648907601006098555050393687257 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (578263160758266334648907601006098555050393687257 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (83669401960220916907619863424631435594285131675 : Int) * 578263160758266334648907601006098555050393687257 = (83669401960220916907619863424631435594285131675 : Int) * 578263160758266334648907601006098555050393687257 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH4)) = q11EdgeS005G005082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 3 2 q11EdgeS005G005082P08LogH4 q11EdgeS005G005082P08LogH3 q11EdgeS005G005082P08LogH4_exact hBridge32
theorem q11EdgeS005G005082P08LogH2_exact : hsum (q11EdgeS005G005082P08LogY ^ 2) 2 4 = q11EdgeS005G005082P08LogH2 := by
  have hBridge1 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge8 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogH2 = N3.frac (232348445060835253248664429418256738059248971251266393633147130762797792) (1148213312163237586757963453476341924526754215834879216834363125063737085) := by simp only [q11EdgeS005G005082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P08LogH3 = N3.frac (83669401960220916907619863424631435594285131675) (578263160758266334648907601006098555050393687257) := by simp only [q11EdgeS005G005082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (578263160758266334648907601006098555050393687257 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (229642662432647517351592690695268384905350843166975843366872625012747417 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6467794832510337859009 : Int) * (83669401960220916907619863424631435594285131675 : Int) * (229642662432647517351592690695268384905350843166975843366872625012747417 : Int) = (541156525637547179414347744597670630779625616858110053254901150010075 : Int) * 397124835224711745682881 * 578263160758266334648907601006098555050393687257 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH3) = N3.frac (541156525637547179414347744597670630779625616858110053254901150010075) (229642662432647517351592690695268384905350843166975843366872625012747417) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (229642662432647517351592690695268384905350843166975843366872625012747417 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1148213312163237586757963453476341924526754215834879216834363125063737085 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 229642662432647517351592690695268384905350843166975843366872625012747417 + (541156525637547179414347744597670630779625616858110053254901150010075 : Int) * 5) * (1148213312163237586757963453476341924526754215834879216834363125063737085 : Int) = (232348445060835253248664429418256738059248971251266393633147130762797792 : Int) * 5 * 229642662432647517351592690695268384905350843166975843366872625012747417 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH3)) = N3.frac (232348445060835253248664429418256738059248971251266393633147130762797792) (1148213312163237586757963453476341924526754215834879216834363125063737085) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1148213312163237586757963453476341924526754215834879216834363125063737085 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1148213312163237586757963453476341924526754215834879216834363125063737085 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (232348445060835253248664429418256738059248971251266393633147130762797792 : Int) * 1148213312163237586757963453476341924526754215834879216834363125063737085 = (232348445060835253248664429418256738059248971251266393633147130762797792 : Int) * 1148213312163237586757963453476341924526754215834879216834363125063737085 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH3)) = q11EdgeS005G005082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 2 3 q11EdgeS005G005082P08LogH3 q11EdgeS005G005082P08LogH2 q11EdgeS005G005082P08LogH3_exact hBridge32
theorem q11EdgeS005G005082P08LogH1_exact : hsum (q11EdgeS005G005082P08LogY ^ 2) 1 5 = q11EdgeS005G005082P08LogH1 := by
  have hBridge1 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge8 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogH1 = N3.frac (153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423) (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885) := by simp only [q11EdgeS005G005082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P08LogH2 = N3.frac (232348445060835253248664429418256738059248971251266393633147130762797792) (1148213312163237586757963453476341924526754215834879216834363125063737085) := by simp only [q11EdgeS005G005082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1148213312163237586757963453476341924526754215834879216834363125063737085 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6467794832510337859009 : Int) * (232348445060835253248664429418256738059248971251266393633147130762797792 : Int) * (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) = (1502782072306282384561539931393823413666795945138502599974603799349904712646788530196072508128 : Int) * 397124835224711745682881 * 1148213312163237586757963453476341924526754215834879216834363125063737085 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH2) = N3.frac (1502782072306282384561539931393823413666795945138502599974603799349904712646788530196072508128) (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 + (1502782072306282384561539931393823413666795945138502599974603799349904712646788530196072508128 : Int) * 3) * (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) = (153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423 : Int) * 3 * 455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH2)) = N3.frac (153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423) (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423 : Int) * 455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 = (153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423 : Int) * 455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH2)) = q11EdgeS005G005082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 1 4 q11EdgeS005G005082P08LogH2 q11EdgeS005G005082P08LogH1 q11EdgeS005G005082P08LogH2_exact hBridge32
theorem q11EdgeS005G005082P08LogH0_exact : hsum (q11EdgeS005G005082P08LogY ^ 2) 0 6 = q11EdgeS005G005082P08LogH0 := by
  have hBridge1 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge8 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P08LogH0 = N3.frac (182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492) (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685) := by simp only [q11EdgeS005G005082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P08LogH1 = N3.frac (153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423) (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885) := by simp only [q11EdgeS005G005082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6467794832510337859009 : Int) * (153497456204188361551087646328439546727343353344946464273105425370563978923246220796267128955423 : Int) * (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) = (992790054040931384757245415274662758750098691758713474566750464029756520048484682984173139010679895544289884419955807 : Int) * 397124835224711745682881 * 455984022395646237499578319191137169941029672199423885019392464713642222631798296798213169341885 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH1) = N3.frac (992790054040931384757245415274662758750098691758713474566750464029756520048484682984173139010679895544289884419955807) (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 + (992790054040931384757245415274662758750098691758713474566750464029756520048484682984173139010679895544289884419955807 : Int) * 1) * (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) = (182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492 : Int) * 1 * 181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH1)) = N3.frac (182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492) (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492 : Int) * 181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 = (182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492 : Int) * 181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P08LogY ^ 2) * q11EdgeS005G005082P08LogH1)) = q11EdgeS005G005082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 0 5 q11EdgeS005G005082P08LogH1 q11EdgeS005G005082P08LogH0 q11EdgeS005G005082P08LogH1_exact hBridge32
theorem q11EdgeS005G005082P08LogP0_exact : (q11EdgeS005G005082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P08LogP0 := by
  have hBridge1 : q11EdgeS005G005082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P08LogP1_exact : (q11EdgeS005G005082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P08LogP1 := by
  have hBridge1 : q11EdgeS005G005082P08LogP1 = N3.frac (6467794832510337859009) (397124835224711745682881) := by simp only [q11EdgeS005G005082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge10 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6467794832510337859009 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 1 * 397124835224711745682881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogP0 * (q11EdgeS005G005082P08LogY ^ 2)) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6467794832510337859009 : Int) * 397124835224711745682881 = (6467794832510337859009 : Int) * 397124835224711745682881 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P08LogP0 * (q11EdgeS005G005082P08LogY ^ 2)) = q11EdgeS005G005082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 0 q11EdgeS005G005082P08LogP0 q11EdgeS005G005082P08LogP1 q11EdgeS005G005082P08LogP0_exact hBridge19
theorem q11EdgeS005G005082P08LogP2_exact : (q11EdgeS005G005082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P08LogP2 := by
  have hBridge1 : q11EdgeS005G005082P08LogP2 = N3.frac (41832369995447429358405154413313889962462081) (157708134752254454904247527547117787741016460161) := by simp only [q11EdgeS005G005082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P08LogP1 = N3.frac (6467794832510337859009) (397124835224711745682881) := by simp only [q11EdgeS005G005082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge10 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge9.trans hBridge8
  have hInt11 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (157708134752254454904247527547117787741016460161 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6467794832510337859009 : Int) * (6467794832510337859009 : Int) * (157708134752254454904247527547117787741016460161 : Int) = (41832369995447429358405154413313889962462081 : Int) * 397124835224711745682881 * 397124835224711745682881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogP1 * (q11EdgeS005G005082P08LogY ^ 2)) = N3.frac (41832369995447429358405154413313889962462081) (157708134752254454904247527547117787741016460161) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (157708134752254454904247527547117787741016460161 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (157708134752254454904247527547117787741016460161 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (41832369995447429358405154413313889962462081 : Int) * 157708134752254454904247527547117787741016460161 = (41832369995447429358405154413313889962462081 : Int) * 157708134752254454904247527547117787741016460161 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P08LogP1 * (q11EdgeS005G005082P08LogY ^ 2)) = q11EdgeS005G005082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 1 q11EdgeS005G005082P08LogP1 q11EdgeS005G005082P08LogP2 q11EdgeS005G005082P08LogP1_exact hBridge19
theorem q11EdgeS005G005082P08LogP3_exact : (q11EdgeS005G005082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P08LogP3 := by
  have hBridge1 : q11EdgeS005G005082P08LogP3 = N3.frac (270563186488215389272726905652374826515109579575889705795886737729) (62629817027085686550434370189618650428732048136447957281874352276203841) := by simp only [q11EdgeS005G005082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P08LogP2 = N3.frac (41832369995447429358405154413313889962462081) (157708134752254454904247527547117787741016460161) := by simp only [q11EdgeS005G005082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge10 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge9.trans hBridge8
  have hInt11 : (157708134752254454904247527547117787741016460161 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (62629817027085686550434370189618650428732048136447957281874352276203841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (41832369995447429358405154413313889962462081 : Int) * (6467794832510337859009 : Int) * (62629817027085686550434370189618650428732048136447957281874352276203841 : Int) = (270563186488215389272726905652374826515109579575889705795886737729 : Int) * 157708134752254454904247527547117787741016460161 * 397124835224711745682881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogP2 * (q11EdgeS005G005082P08LogY ^ 2)) = N3.frac (270563186488215389272726905652374826515109579575889705795886737729) (62629817027085686550434370189618650428732048136447957281874352276203841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (62629817027085686550434370189618650428732048136447957281874352276203841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (62629817027085686550434370189618650428732048136447957281874352276203841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (270563186488215389272726905652374826515109579575889705795886737729 : Int) * 62629817027085686550434370189618650428732048136447957281874352276203841 = (270563186488215389272726905652374826515109579575889705795886737729 : Int) * 62629817027085686550434370189618650428732048136447957281874352276203841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P08LogP2 * (q11EdgeS005G005082P08LogY ^ 2)) = q11EdgeS005G005082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 2 q11EdgeS005G005082P08LogP2 q11EdgeS005G005082P08LogP3 q11EdgeS005G005082P08LogP2_exact hBridge19
theorem q11EdgeS005G005082P08LogP4_exact : (q11EdgeS005G005082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P08LogP4 := by
  have hBridge1 : q11EdgeS005G005082P08LogP4 = N3.frac (1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561) (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921) := by simp only [q11EdgeS005G005082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P08LogP3 = N3.frac (270563186488215389272726905652374826515109579575889705795886737729) (62629817027085686550434370189618650428732048136447957281874352276203841) := by simp only [q11EdgeS005G005082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge10 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge9.trans hBridge8
  have hInt11 : (62629817027085686550434370189618650428732048136447957281874352276203841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (270563186488215389272726905652374826515109579575889705795886737729 : Int) * (6467794832510337859009 : Int) * (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 : Int) = (1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561 : Int) * 62629817027085686550434370189618650428732048136447957281874352276203841 * 397124835224711745682881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogP3 * (q11EdgeS005G005082P08LogY ^ 2)) = N3.frac (1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561) (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561 : Int) * 24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 = (1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561 : Int) * 24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P08LogP3 * (q11EdgeS005G005082P08LogY ^ 2)) = q11EdgeS005G005082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 3 q11EdgeS005G005082P08LogP3 q11EdgeS005G005082P08LogP4 q11EdgeS005G005082P08LogP3_exact hBridge19
theorem q11EdgeS005G005082P08LogP5_exact : (q11EdgeS005G005082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P08LogP5 := by
  have hBridge1 : q11EdgeS005G005082P08LogP5 = N3.frac (11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049) (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401) := by simp only [q11EdgeS005G005082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P08LogP4 = N3.frac (1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561) (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921) := by simp only [q11EdgeS005G005082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge10 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge9.trans hBridge8
  have hInt11 : (24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1749947179436010360960059958096470446087104818074721018378422355833161352619275362850561 : Int) * (6467794832510337859009 : Int) * (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 : Int) = (11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049 : Int) * 24871855767035249318158817410425663814965254847241302819239588984380484870825361643538900145921 * 397124835224711745682881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogP4 * (q11EdgeS005G005082P08LogY ^ 2)) = N3.frac (11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049) (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049 : Int) * 9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 = (11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049 : Int) * 9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P08LogP4 * (q11EdgeS005G005082P08LogY ^ 2)) = q11EdgeS005G005082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 4 q11EdgeS005G005082P08LogP4 q11EdgeS005G005082P08LogP5 q11EdgeS005G005082P08LogP4_exact hBridge19
theorem q11EdgeS005G005082P08LogP6_exact : (q11EdgeS005G005082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P08LogP6 := by
  have hBridge1 : q11EdgeS005G005082P08LogP6 = N3.frac (73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441) (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281) := by simp only [q11EdgeS005G005082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P08LogP5 = N3.frac (11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049) (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401) := by simp only [q11EdgeS005G005082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge10 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge9.trans hBridge8
  have hInt11 : (9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11318299324322268784248142235115586385418134146721717026889358703275202256732116382529546707082928915954554049 : Int) * (6467794832510337859009 : Int) * (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 : Int) = (73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441 : Int) * 9877231623216669952441004956752745159350290862636739849996146388813653355814584321017711030780141059707150212691678401 * 397124835224711745682881 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P08LogP5 * (q11EdgeS005G005082P08LogY ^ 2)) = N3.frac (73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441) (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441 : Int) * 3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 = (73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441 : Int) * 3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P08LogP5 * (q11EdgeS005G005082P08LogY ^ 2)) = q11EdgeS005G005082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08LogY ^ 2) 5 q11EdgeS005G005082P08LogP5 q11EdgeS005G005082P08LogP6 q11EdgeS005G005082P08LogP5_exact hBridge19
def q11EdgeS005G005082P08LogPositive : QI := ⟨((282175266359 : Rat) / 1099511627776), ((282175266371 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P08LogPositive_exact : logPos q11EdgeS005G005082P08LogArgument q11EdgeS005G005082P08LogK = q11EdgeS005G005082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P08LogArgument q11EdgeS005G005082P08LogK q11EdgeS005G005082P08LogDown q11EdgeS005G005082P08LogUp q11EdgeS005G005082P08LogY q11EdgeS005G005082P08LogH0 q11EdgeS005G005082P08LogP6 q11EdgeS005G005082P08LogPositive
    q11EdgeS005G005082P08LogDown_exact q11EdgeS005G005082P08LogUp_exact q11EdgeS005G005082P08LogY_exact q11EdgeS005G005082P08LogH0_exact q11EdgeS005G005082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P08LogDown = N3.frac (355300508447) (274877906944) := by simp only [q11EdgeS005G005082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P08LogUp = N3.frac (1421202033789) (1099511627776) := by simp only [q11EdgeS005G005082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P08LogY = N3.frac (80422601503) (630178415391) := by simp only [q11EdgeS005G005082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P08LogH0 = N3.frac (182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492) (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685) := by simp only [q11EdgeS005G005082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P08LogP6 = N3.frac (73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441) (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281) := by simp only [q11EdgeS005G005082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (355300508447 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (630178415391 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 630178415391 ≤ (80422601503 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G005082P08LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (80422601503 : Int) * (182075369813013213846175669622408324013505431173432277391162767592280068043315863901642208703313265990175377117100726492 : Int) * (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 : Int) = (14642974909983317320824307818577127121288252881387137725387239711884542691417316665319954137831321146501317066971336693377911117476 : Int) * 630178415391 * 181082579758972282461418424207133661254755332481673563916596017128250311523267379218658035564302586094631087232680770685 := by decide +kernel
  have hBridge21 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0) = N3.frac (14642974909983317320824307818577127121288252881387137725387239711884542691417316665319954137831321146501317066971336693377911117476) (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (14642974909983317320824307818577127121288252881387137725387239711884542691417316665319954137831321146501317066971336693377911117476 : Int) * (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 : Int) = (29285949819966634641648615637154254242576505762774275450774479423769085382834633330639908275662642293002634133942673386755822234952 : Int) * 1 * 114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) = N3.frac (29285949819966634641648615637154254242576505762774275450774479423769085382834633330639908275662642293002634133942673386755822234952) (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2471871041230414103374359109825182733115748408420595451194990327016084555991551096970501127716620783332900388133161162731312544962671549561173003842547871 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (80422601503 : Int) * (73204437882656818590072695325176148798311564446829330806362915400464630833601206783169250710883128356210195023768059182910032077441 : Int) * (2471871041230414103374359109825182733115748408420595451194990327016084555991551096970501127716620783332900388133161162731312544962671549561173003842547871 : Int) = (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823 : Int) * 630178415391 * 3922493980846232184679766166880524084382457770196801271030587472665379778486046056627403081673792616966176911818514111135135479860625783153281 := by decide +kernel
  have hBridge31 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) = N3.frac (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823) (2471871041230414103374359109825182733115748408420595451194990327016084555991551096970501127716620783332900388133161162731312544962671549561173003842547871) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (630178415391 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (80422601503 : Int) * (80422601503 : Int) * (397124835224711745682881 : Int) = (6467794832510337859009 : Int) * 630178415391 * 630178415391 := by decide +kernel
  have hBridge36 : (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) = N3.frac (6467794832510337859009) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G005082P08LogY ^ 2) = (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogY) := pow_two q11EdgeS005G005082P08LogY
  have hBridge38 : (q11EdgeS005G005082P08LogY ^ 2) = N3.frac (6467794832510337859009) (397124835224711745682881) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 397124835224711745682881 - (6467794832510337859009 : Int) * 1) * (397124835224711745682881 : Int) = (390657040392201407823872 : Int) * 1 * 397124835224711745682881 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2)) = N3.frac (390657040392201407823872) (397124835224711745682881) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2471871041230414103374359109825182733115748408420595451194990327016084555991551096970501127716620783332900388133161162731312544962671549561173003842547871 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (397124835224711745682881 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2431612781537198198556582705991132482614554543192612488414646734619710998964246632887387295630426403736302106970079486426516616090160822485761709679050752 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (390657040392201407823872 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823 : Int) * 397124835224711745682881 * (2431612781537198198556582705991132482614554543192612488414646734619710998964246632887387295630426403736302106970079486426516616090160822485761709679050752 : Int) = (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823 : Int) * 2471871041230414103374359109825182733115748408420595451194990327016084555991551096970501127716620783332900388133161162731312544962671549561173003842547871 * (390657040392201407823872 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))) = N3.frac (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823) (2431612781537198198556582705991132482614554543192612488414646734619710998964246632887387295630426403736302106970079486426516616090160822485761709679050752) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2431612781537198198556582705991132482614554543192612488414646734619710998964246632887387295630426403736302106970079486426516616090160822485761709679050752 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823 : Int) * (1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 : Int) = (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823 : Int) * 1 * 2431612781537198198556582705991132482614554543192612488414646734619710998964246632887387295630426403736302106970079486426516616090160822485761709679050752 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2)))) = N3.frac (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823) (1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G005082P08LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G005082P08LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G005082P08LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G005082P08LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1421202033789 : Int) * 274877906944 - (355300508447 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G005082P08LogUp - q11EdgeS005G005082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1421202033788 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (355300508447 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1421202033788 : Int) = (1 : Int) * 1099511627776 * (355300508447 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G005082P08LogUp - q11EdgeS005G005082P08LogDown) / q11EdgeS005G005082P08LogDown) = N3.frac (1) (1421202033788) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((29285949819966634641648615637154254242576505762774275450774479423769085382834633330639908275662642293002634133942673386755822234952 : Int) * 1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 - (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823 : Int) * 114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835) * (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) = (17161143722290232681592299179939576252849634467529396498910928590646245957448363886093513528407163051562179726428758105090388125804680443473453467882900951 : Int) * 114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 * 1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) = N3.frac (17161143722290232681592299179939576252849634467529396498910928590646245957448363886093513528407163051562179726428758105090388125804680443473453467882900951) (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G005082P08LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((17161143722290232681592299179939576252849634467529396498910928590646245957448363886093513528407163051562179726428758105090388125804680443473453467882900951 : Int) * 1 + (0 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) * (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) = (17161143722290232681592299179939576252849634467529396498910928590646245957448363886093513528407163051562179726428758105090388125804680443473453467882900951 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) + ((q11EdgeS005G005082P08LogK : Rat) * L2.lo)) = N3.frac (17161143722290232681592299179939576252849634467529396498910928590646245957448363886093513528407163051562179726428758105090388125804680443473453467882900951) (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((29285949819966634641648615637154254242576505762774275450774479423769085382834633330639908275662642293002634133942673386755822234952 : Int) * 1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 + (5887291336088026396375178687937772418086843266743857903292286402048868666576716555542721177324453296997491949702412237166893297664984778993823 : Int) * 114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835) * (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) = (17161143722937834728561982083540845908522789433518949258252752960008397461673739439416952349516862381067869589098482219557653471893038706216601793572221481 : Int) * 114114333167423523676227123661063726207657888186708398056696033760582675736134744462815404553421126191157969725018259379229945612835 * 1215806390768599099278291352995566241307277271596306244207323367309855499482123316443693647815213201868151053485039743213258308045080411242880854839525376 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) = N3.frac (17161143722937834728561982083540845908522789433518949258252752960008397461673739439416952349516862381067869589098482219557653471893038706216601793572221481) (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1421202033788 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((17161143722937834728561982083540845908522789433518949258252752960008397461673739439416952349516862381067869589098482219557653471893038706216601793572221481 : Int) * 1421202033788 + (1 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) * (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) = (17161143722984885992142039567710811718646861416811792976766513341916435165879942430091276008996904869129497098401507421894169779448555942511416353845260841 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 * 1421202033788 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) + ((q11EdgeS005G005082P08LogUp - q11EdgeS005G005082P08LogDown) / q11EdgeS005G005082P08LogDown)) = N3.frac (17161143722984885992142039567710811718646861416811792976766513341916435165879942430091276008996904869129497098401507421894169779448555942511416353845260841) (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G005082P08LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((17161143722984885992142039567710811718646861416811792976766513341916435165879942430091276008996904869129497098401507421894169779448555942511416353845260841 : Int) * 1 + (0 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) * (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Int) = (17161143722984885992142039567710811718646861416811792976766513341916435165879942430091276008996904869129497098401507421894169779448555942511416353845260841 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) + ((q11EdgeS005G005082P08LogUp - q11EdgeS005G005082P08LogDown) / q11EdgeS005G005082P08LogDown)) + ((q11EdgeS005G005082P08LogK : Rat) * L2.hi)) = N3.frac (17161143722984885992142039567710811718646861416811792976766513341916435165879942430091276008996904869129497098401507421894169779448555942511416353845260841) (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Nat) := by decide +kernel
  have hInt113 : (282175266359 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 ≤ (17161143722290232681592299179939576252849634467529396498910928590646245957448363886093513528407163051562179726428758105090388125804680443473453467882900951 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (17161143722290232681592299179939576252849634467529396498910928590646245957448363886093513528407163051562179726428758105090388125804680443473453467882900951 : Int) * 1099511627776 < ((282175266359 : Int)+1) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) + ((q11EdgeS005G005082P08LogK : Rat) * L2.lo))) = N3.frac (282175266359) 1099511627776 := root129_rdn_cert (282175266359 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 : Nat) := by decide +kernel
  have hInt117 : ((282175266371 : Int)-1) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 < (17161143722984885992142039567710811718646861416811792976766513341916435165879942430091276008996904869129497098401507421894169779448555942511416353845260841 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (17161143722984885992142039567710811718646861416811792976766513341916435165879942430091276008996904869129497098401507421894169779448555942511416353845260841 : Int) * 1099511627776 ≤ (282175266371 : Int) * 66869351492272950460306024414756143271900249937796843431402785202042052471516782404403150629836726102748307941677185876729206942479422618358447016173895680 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) + ((q11EdgeS005G005082P08LogUp - q11EdgeS005G005082P08LogDown) / q11EdgeS005G005082P08LogDown)) + ((q11EdgeS005G005082P08LogK : Rat) * L2.hi))) = N3.frac (282175266371) 1099511627776 := root129_rup_cert (282175266371 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G005082P08LogPositive.lo = N3.frac (282175266359) (1099511627776) := by simp only [q11EdgeS005G005082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G005082P08LogPositive.hi = N3.frac (282175266371) (1099511627776) := by simp only [q11EdgeS005G005082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (282175266359 : Int) * 1099511627776 = (282175266359 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) + ((q11EdgeS005G005082P08LogK : Rat) * L2.lo))) = q11EdgeS005G005082P08LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (282175266371 : Int) * 1099511627776 = (282175266371 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P08LogY * q11EdgeS005G005082P08LogP6) / ((1 : Rat) - (q11EdgeS005G005082P08LogY ^ 2))))) + ((q11EdgeS005G005082P08LogUp - q11EdgeS005G005082P08LogDown) / q11EdgeS005G005082P08LogDown)) + ((q11EdgeS005G005082P08LogK : Rat) * L2.hi))) = q11EdgeS005G005082P08LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G005082P08LogValue : QI := ⟨((282175266359 : Rat) / 1099511627776), ((282175266371 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P08LogValue_exact : logI q11EdgeS005G005082P08LogArgument = q11EdgeS005G005082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P08LogArgument q11EdgeS005G005082P08LogK q11EdgeS005G005082P08LogPositive q11EdgeS005G005082P08LogValue q11EdgeS005G005082P08LogK_exact q11EdgeS005G005082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P08LogArgument = N3.frac (164161910984304259293615047755110324331201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (164161910984304259293615047755110324331201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P08LogPositive.lo = N3.frac (282175266359) (1099511627776) := by simp only [q11EdgeS005G005082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P08LogPositive.hi = N3.frac (282175266371) (1099511627776) := by simp only [q11EdgeS005G005082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P08LogValue.lo = N3.frac (282175266359) (1099511627776) := by simp only [q11EdgeS005G005082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P08LogValue.hi = N3.frac (282175266371) (1099511627776) := by simp only [q11EdgeS005G005082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (282175266359 : Int) * 1099511627776 = (282175266359 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P08LogPositive.lo = q11EdgeS005G005082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (282175266371 : Int) * 1099511627776 = (282175266371 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P08LogPositive.hi = q11EdgeS005G005082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P08AtanMagnitude : Rat := ((12322607824157704351 : Rat) / 404981560470000000000)
def q11EdgeS005G005082P08AtanReduced : Rat := ((12322607824157704351 : Rat) / 404981560470000000000)
def q11EdgeS005G005082P08AtanRatio : Rat := ((12322607824157704351 : Rat) / 404981560470000000000)
def q11EdgeS005G005082P08AtanDown : Rat := ((33455475285 : Rat) / 1099511627776)
def q11EdgeS005G005082P08AtanUp : Rat := ((16727737643 : Rat) / 549755813888)
def q11EdgeS005G005082P08AtanIndex : Nat := 0
theorem q11EdgeS005G005082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P08AtanArgument = q11EdgeS005G005082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P08AtanArgument = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 404981560470000000000 ≤ (12322607824157704351 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P08AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P08AtanMagnitude = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12322607824157704351 : Int) * 404981560470000000000 = (12322607824157704351 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P08AtanArgument = q11EdgeS005G005082P08AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P08AtanMagnitude = q11EdgeS005G005082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P08AtanMagnitude = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (12322607824157704351 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P08AtanReduced = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (12322607824157704351 : Int) * 404981560470000000000 = (12322607824157704351 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P08AtanMagnitude = q11EdgeS005G005082P08AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P08AtanIndex_exact : atIdx q11EdgeS005G005082P08AtanReduced = q11EdgeS005G005082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P08AtanReduced = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (12322607824157704351 : Int) * 8 < (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G005082P08AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G005082P08AtanIndex]
theorem q11EdgeS005G005082P08AtanRatio_exact : (q11EdgeS005G005082P08AtanReduced - (q11EdgeS005G005082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P08AtanReduced * ((q11EdgeS005G005082P08AtanIndex : Rat) / 4)) = q11EdgeS005G005082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P08AtanReduced = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G005082P08AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G005082P08AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G005082P08AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((12322607824157704351 : Int) * 1 - (0 : Int) * 404981560470000000000) * (404981560470000000000 : Int) = (12322607824157704351 : Int) * 404981560470000000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P08AtanReduced - ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (12322607824157704351) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (12322607824157704351 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 404981560470000000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P08AtanReduced * ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P08AtanReduced * ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (12322607824157704351 : Int) * 1 * (404981560470000000000 : Int) = (12322607824157704351 : Int) * 404981560470000000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P08AtanReduced - ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P08AtanReduced * ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (12322607824157704351) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P08AtanRatio = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (12322607824157704351 : Int) * 404981560470000000000 = (12322607824157704351 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P08AtanReduced - ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P08AtanReduced * ((q11EdgeS005G005082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P08AtanDown_exact : rdn q11EdgeS005G005082P08AtanRatio = q11EdgeS005G005082P08AtanDown := by
  have hBridge1 : q11EdgeS005G005082P08AtanRatio = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (404981560470000000000 : Nat) := by decide +kernel
  have hInt3 : (33455475285 : Int) * 404981560470000000000 ≤ (12322607824157704351 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12322607824157704351 : Int) * 1099511627776 < ((33455475285 : Int)+1) * 404981560470000000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P08AtanRatio) = N3.frac (33455475285) 1099511627776 := root129_rdn_cert (33455475285 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33455475285 : Int) * 1099511627776 = (33455475285 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P08AtanRatio) = q11EdgeS005G005082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P08AtanUp_exact : rup q11EdgeS005G005082P08AtanRatio = q11EdgeS005G005082P08AtanUp := by
  have hBridge1 : q11EdgeS005G005082P08AtanRatio = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (404981560470000000000 : Nat) := by decide +kernel
  have hInt3 : ((33455475286 : Int)-1) * 404981560470000000000 < (12322607824157704351 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (12322607824157704351 : Int) * 1099511627776 ≤ (33455475286 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P08AtanRatio) = N3.frac (33455475286) 1099511627776 := root129_rup_cert (33455475286 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P08AtanUp = N3.frac (16727737643) (549755813888) := by simp only [q11EdgeS005G005082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (33455475286 : Int) * 549755813888 = (16727737643 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P08AtanRatio) = q11EdgeS005G005082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P08AtanH0 : Rat := ((198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177 : Rat) / (77 * 2 ^ 400))
def q11EdgeS005G005082P08AtanH1 : Rat := ((164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757 : Rat) / (231 * 2 ^ 320))
def q11EdgeS005G005082P08AtanH2 : Rat := ((135957318998439706042070368703624468507938564642439012827223909247591667877 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G005082P08AtanH3 : Rat := ((16064950146675594154710649209795362403656207620311 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G005082P08AtanH4 : Rat := ((13288110596322013709286911 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P08AtanP1 : Rat := ((1119268826545245831225 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082P08AtanP2 : Rat := ((1252762706075971599090492800168241185000625 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082P08AtanP3 : Rat := ((1402178243969299441525432036751348114443108837778194780269515625 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082P08AtanP4 : Rat := ((1569414397734791208117277482292932730825785623949093826339104212330414526481250390625 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082P08AtanP5 : Rat := ((1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082P08AtanP6 : Rat := ((1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082P08AtanH6_exact : hsum (-q11EdgeS005G005082P08AtanDown ^ 2) 6 0 = q11EdgeS005G005082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge8 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (-1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P08AtanH5_exact : hsum (-q11EdgeS005G005082P08AtanDown ^ 2) 5 1 = q11EdgeS005G005082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge8 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (-1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1119268826545245831225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH6)) = q11EdgeS005G005082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P08AtanDown ^ 2) 5 0 q11EdgeS005G005082P08AtanH6 q11EdgeS005G005082P08AtanH5 q11EdgeS005G005082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_d0f07e661d74d801 : q11EdgeS005G005082P08AtanH4 = N3.frac (13288110596322013709286911) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanH4_exact : hsum (-q11EdgeS005G005082P08AtanDown ^ 2) 4 2 = q11EdgeS005G005082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge8 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (-1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P08AtanH4 = N3.frac (13288110596322013709286911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0f07e661d74d801
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1119268826545245831225 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-1119268826545245831225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH5) = N3.frac (-1119268826545245831225) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-1119268826545245831225 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13288110596322013709286911 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH5)) = N3.frac (13288110596322013709286911) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13288110596322013709286911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13288110596322013709286911 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH5)) = q11EdgeS005G005082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P08AtanDown ^ 2) 4 1 q11EdgeS005G005082P08AtanH5 q11EdgeS005G005082P08AtanH4 q11EdgeS005G005082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_c08f0939fe693586 : q11EdgeS005G005082P08AtanH3 = N3.frac (16064950146675594154710649209795362403656207620311) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanH3_exact : hsum (-q11EdgeS005G005082P08AtanDown ^ 2) 3 3 = q11EdgeS005G005082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge8 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (-1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P08AtanH3 = N3.frac (16064950146675594154710649209795362403656207620311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c08f0939fe693586
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P08AtanH4 = N3.frac (13288110596322013709286911) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_d0f07e661d74d801
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-1119268826545245831225 : Int) * (13288110596322013709286911 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-1652551994905420789983421440535830365578621775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH4) = N3.frac (-1652551994905420789983421440535830365578621775) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-1652551994905420789983421440535830365578621775 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (16064950146675594154710649209795362403656207620311 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH4)) = N3.frac (16064950146675594154710649209795362403656207620311) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (16064950146675594154710649209795362403656207620311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (16064950146675594154710649209795362403656207620311 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH4)) = q11EdgeS005G005082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P08AtanDown ^ 2) 3 2 q11EdgeS005G005082P08AtanH4 q11EdgeS005G005082P08AtanH3 q11EdgeS005G005082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_a2be5a4f0bd40048 : q11EdgeS005G005082P08AtanH2 = N3.frac (135957318998439706042070368703624468507938564642439012827223909247591667877) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanH2_exact : hsum (-q11EdgeS005G005082P08AtanDown ^ 2) 2 4 = q11EdgeS005G005082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge8 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (-1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P08AtanH2 = N3.frac (135957318998439706042070368703624468507938564642439012827223909247591667877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2be5a4f0bd40048
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P08AtanH3 = N3.frac (16064950146675594154710649209795362403656207620311) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_c08f0939fe693586
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1119268826545245831225 : Int) * (16064950146675594154710649209795362403656207620311 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-17980997899177467168707770716051442155539083396729389627953650388010975 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH3) = N3.frac (-17980997899177467168707770716051442155539083396729389627953650388010975) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-17980997899177467168707770716051442155539083396729389627953650388010975 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135957318998439706042070368703624468507938564642439012827223909247591667877 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH3)) = N3.frac (135957318998439706042070368703624468507938564642439012827223909247591667877) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135957318998439706042070368703624468507938564642439012827223909247591667877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135957318998439706042070368703624468507938564642439012827223909247591667877 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH3)) = q11EdgeS005G005082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P08AtanDown ^ 2) 2 3 q11EdgeS005G005082P08AtanH3 q11EdgeS005G005082P08AtanH2 q11EdgeS005G005082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_48eaf9b99f437f82 : q11EdgeS005G005082P08AtanH1 = N3.frac (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757) (((231 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanH1_exact : hsum (-q11EdgeS005G005082P08AtanDown ^ 2) 1 5 = q11EdgeS005G005082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge8 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (-1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P08AtanH1 = N3.frac (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48eaf9b99f437f82
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P08AtanH2 = N3.frac (135957318998439706042070368703624468507938564642439012827223909247591667877) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a2be5a4f0bd40048
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1119268826545245831225 : Int) * (135957318998439706042070368703624468507938564642439012827223909247591667877 : Int) * (((77 * 2 ^ 320 : Nat) : Int) : Int) = (-30434557779124253404383990037449242763100863585865524370685180040606121427793757136595799211865 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH2) = N3.frac (-30434557779124253404383990037449242763100863585865524370685180040606121427793757136595799211865) (((77 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 320 : Nat) : Int) + (-30434557779124253404383990037449242763100863585865524370685180040606121427793757136595799211865 : Int) * 3) * (((231 * 2 ^ 320 : Nat) : Int) : Int) = (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757 : Int) * 3 * ((77 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH2)) = N3.frac (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757) (((231 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt31 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt32 : (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) = (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757 : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH2)) = q11EdgeS005G005082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P08AtanDown ^ 2) 1 4 q11EdgeS005G005082P08AtanH2 q11EdgeS005G005082P08AtanH1 q11EdgeS005G005082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_2dbd3e1aa95b6109 : q11EdgeS005G005082P08AtanH0 = N3.frac (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177) (((77 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanH0_exact : hsum (-q11EdgeS005G005082P08AtanDown ^ 2) 0 6 = q11EdgeS005G005082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge8 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (-1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P08AtanH0 = N3.frac (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2dbd3e1aa95b6109
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P08AtanH1 = N3.frac (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757) (((231 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_48eaf9b99f437f82
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((231 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 231 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 230)
  have hInt22 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-1119268826545245831225 : Int) * (164379698092572703584203519404943165096118945630704666712810148262189100520825941080358293296480757 : Int) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (-61328357263978544794445605357984513237125294286384141132084147230206364124924541658323539755072839656081092572560745775 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((231 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH1) = N3.frac (-61328357263978544794445605357984513237125294286384141132084147230206364124924541658323539755072839656081092572560745775) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 400 : Nat) : Int) + (-61328357263978544794445605357984513237125294286384141132084147230206364124924541658323539755072839656081092572560745775 : Int) * 1) * (((77 * 2 ^ 400 : Nat) : Int) : Int) = (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177 : Int) * 1 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH1)) = N3.frac (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177) (((77 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) = (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177 : Int) * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P08AtanDown ^ 2)) * q11EdgeS005G005082P08AtanH1)) = q11EdgeS005G005082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P08AtanDown ^ 2) 0 5 q11EdgeS005G005082P08AtanH1 q11EdgeS005G005082P08AtanH0 q11EdgeS005G005082P08AtanH1_exact hBridge33
theorem q11EdgeS005G005082P08AtanP0_exact : (q11EdgeS005G005082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_43bb1bbcfbaf7e96 : q11EdgeS005G005082P08AtanP1 = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanP1_exact : (q11EdgeS005G005082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P08AtanP1 = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43bb1bbcfbaf7e96
  have hBridge2 : q11EdgeS005G005082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge10 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1119268826545245831225 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P08AtanP0 * (q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1119268826545245831225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (1119268826545245831225 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P08AtanP0 * (q11EdgeS005G005082P08AtanDown ^ 2)) = q11EdgeS005G005082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08AtanDown ^ 2) 0 q11EdgeS005G005082P08AtanP0 q11EdgeS005G005082P08AtanP1 q11EdgeS005G005082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ba35243f01e262c9 : q11EdgeS005G005082P08AtanP2 = N3.frac (1252762706075971599090492800168241185000625) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanP2_exact : (q11EdgeS005G005082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P08AtanP2 = N3.frac (1252762706075971599090492800168241185000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba35243f01e262c9
  have hBridge2 : q11EdgeS005G005082P08AtanP1 = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_43bb1bbcfbaf7e96
  have hBridge3 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge10 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1119268826545245831225 : Int) * (1119268826545245831225 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (1252762706075971599090492800168241185000625 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P08AtanP1 * (q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (1252762706075971599090492800168241185000625) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1252762706075971599090492800168241185000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (1252762706075971599090492800168241185000625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P08AtanP1 * (q11EdgeS005G005082P08AtanDown ^ 2)) = q11EdgeS005G005082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08AtanDown ^ 2) 1 q11EdgeS005G005082P08AtanP1 q11EdgeS005G005082P08AtanP2 q11EdgeS005G005082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_16d4ba968c61e93a : q11EdgeS005G005082P08AtanP3 = N3.frac (1402178243969299441525432036751348114443108837778194780269515625) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanP3_exact : (q11EdgeS005G005082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P08AtanP3 = N3.frac (1402178243969299441525432036751348114443108837778194780269515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16d4ba968c61e93a
  have hBridge2 : q11EdgeS005G005082P08AtanP2 = N3.frac (1252762706075971599090492800168241185000625) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ba35243f01e262c9
  have hBridge3 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge10 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1252762706075971599090492800168241185000625 : Int) * (1119268826545245831225 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1402178243969299441525432036751348114443108837778194780269515625 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P08AtanP2 * (q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (1402178243969299441525432036751348114443108837778194780269515625) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1402178243969299441525432036751348114443108837778194780269515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1402178243969299441525432036751348114443108837778194780269515625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P08AtanP2 * (q11EdgeS005G005082P08AtanDown ^ 2)) = q11EdgeS005G005082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08AtanDown ^ 2) 2 q11EdgeS005G005082P08AtanP2 q11EdgeS005G005082P08AtanP3 q11EdgeS005G005082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0edd4cd7f28a80a6 : q11EdgeS005G005082P08AtanP4 = N3.frac (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanP4_exact : (q11EdgeS005G005082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P08AtanP4 = N3.frac (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0edd4cd7f28a80a6
  have hBridge2 : q11EdgeS005G005082P08AtanP3 = N3.frac (1402178243969299441525432036751348114443108837778194780269515625) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_16d4ba968c61e93a
  have hBridge3 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge10 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1402178243969299441525432036751348114443108837778194780269515625 : Int) * (1119268826545245831225 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P08AtanP3 * (q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P08AtanP3 * (q11EdgeS005G005082P08AtanDown ^ 2)) = q11EdgeS005G005082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08AtanDown ^ 2) 3 q11EdgeS005G005082P08AtanP3 q11EdgeS005G005082P08AtanP4 q11EdgeS005G005082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_6c3dc27f942d1a2d : q11EdgeS005G005082P08AtanP5 = N3.frac (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanP5_exact : (q11EdgeS005G005082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P08AtanP5 = N3.frac (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c3dc27f942d1a2d
  have hBridge2 : q11EdgeS005G005082P08AtanP4 = N3.frac (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_0edd4cd7f28a80a6
  have hBridge3 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge10 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1569414397734791208117277482292932730825785623949093826339104212330414526481250390625 : Int) * (1119268826545245831225 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P08AtanP4 * (q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P08AtanP4 * (q11EdgeS005G005082P08AtanDown ^ 2)) = q11EdgeS005G005082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08AtanDown ^ 2) 4 q11EdgeS005G005082P08AtanP4 q11EdgeS005G005082P08AtanP5 q11EdgeS005G005082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_7857d7ec91478c18 : q11EdgeS005G005082P08AtanP6 = N3.frac (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanP6_exact : (q11EdgeS005G005082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P08AtanP6 = N3.frac (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7857d7ec91478c18
  have hBridge2 : q11EdgeS005G005082P08AtanP5 = N3.frac (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_6c3dc27f942d1a2d
  have hBridge3 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (33455475285 : Int) * (33455475285 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (1119268826545245831225 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P08AtanDown ^ 2) = (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanDown) := pow_two q11EdgeS005G005082P08AtanDown
  have hBridge10 : (q11EdgeS005G005082P08AtanDown ^ 2) = N3.frac (1119268826545245831225) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1756596611315833472693935827293973533845136411607294393964195980054498466122010798566969299863684072265625 : Int) * (1119268826545245831225 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P08AtanP5 * (q11EdgeS005G005082P08AtanDown ^ 2)) = N3.frac (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P08AtanP5 * (q11EdgeS005G005082P08AtanDown ^ 2)) = q11EdgeS005G005082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P08AtanDown ^ 2) 5 q11EdgeS005G005082P08AtanP5 q11EdgeS005G005082P08AtanP6 q11EdgeS005G005082P08AtanP5_exact hBridge19
def q11EdgeS005G005082P08AtanSeries : QI := ⟨((104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Rat) / (1001 * 2 ^ 520)), ((104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G005082P08AtanShifted : QI := ⟨((104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Rat) / (1001 * 2 ^ 520)), ((104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G005082P08AtanPositive : QI := ⟨((104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Rat) / (1001 * 2 ^ 520)), ((104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Rat) / (1001 * 2 ^ 520))⟩
def q11EdgeS005G005082P08AtanValue : QI := ⟨((33445156239 : Rat) / 1099511627776), ((33445156241 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_edb021695dc1f6b9 : q11EdgeS005G005082P08AtanSeries.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_3bcd5936d086c473 : q11EdgeS005G005082P08AtanSeries.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanSeries_exact : atser q11EdgeS005G005082P08AtanRatio = q11EdgeS005G005082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P08AtanRatio q11EdgeS005G005082P08AtanDown q11EdgeS005G005082P08AtanUp q11EdgeS005G005082P08AtanH0 q11EdgeS005G005082P08AtanP6 q11EdgeS005G005082P08AtanSeries
    q11EdgeS005G005082P08AtanDown_exact q11EdgeS005G005082P08AtanUp_exact q11EdgeS005G005082P08AtanH0_exact q11EdgeS005G005082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P08AtanDown = N3.frac (33455475285) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P08AtanUp = N3.frac (16727737643) (549755813888) := by simp only [q11EdgeS005G005082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P08AtanH0 = N3.frac (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177) (((77 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_2dbd3e1aa95b6109
  have hBridge7 : q11EdgeS005G005082P08AtanP6 = N3.frac (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_7857d7ec91478c18
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (33455475285 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((77 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt14 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt15 : (33455475285 : Int) * (198771912255427982858711330638873929810150220753563826346828686306399660531171847444824368662815540180908463149328996244177 : Int) * (((77 * 2 ^ 440 : Nat) : Int) : Int) = (6650008797813659487627020569138310018994305452558148668016358952852771780233009714278112066964553803036307517739709498180921448665445 : Int) * 1099511627776 * ((77 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanH0) = N3.frac (6650008797813659487627020569138310018994305452558148668016358952852771780233009714278112066964553803036307517739709498180921448665445) (((77 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (33455475285 : Int) * (1966103827860828225657564473557347894271627739124091242539020090739808574228802336232557490769540846332875955079513672119140625 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (65776938020741833123117051118391888506951234902986462112849127293864123120742784494978587144781989415287514398133439867401502755126953125 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanP6) = N3.frac (65776938020741833123117051118391888506951234902986462112849127293864123120742784494978587144781989415287514398133439867401502755126953125) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (65776938020741833123117051118391888506951234902986462112849127293864123120742784494978587144781989415287514398133439867401502755126953125 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (65776938020741833123117051118391888506951234902986462112849127293864123120742784494978587144781989415287514398133439867401502755126953125 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanP6) / (13 : Rat)) = N3.frac (65776938020741833123117051118391888506951234902986462112849127293864123120742784494978587144781989415287514398133439867401502755126953125) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt32 : ((6650008797813659487627020569138310018994305452558148668016358952852771780233009714278112066964553803036307517739709498180921448665445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (65776938020741833123117051118391888506951234902986462112849127293864123120742784494978587144781989415287514398133439867401502755126953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanH0) - ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanP6) / (13 : Rat))) = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((77 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt37 : ((6650008797813659487627020569138310018994305452558148668016358952852771780233009714278112066964553803036307517739709498180921448665445 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (65776938020741833123117051118391888506951234902986462112849127293864123120742784494978587144781989415287514398133439867401502755126953125 : Int) * ((77 * 2 ^ 440 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (104511775372437850625588083877407159255056611848635230552682749920463086724625830153523113884254225681924290951313399190480083166874556579721801931272366138785 : Int) * ((77 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanH0) + ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanP6) / (13 : Rat))) = N3.frac (104511775372437850625588083877407159255056611848635230552682749920463086724625830153523113884254225681924290951313399190480083166874556579721801931272366138785) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((16727737643 : Int) * 1099511627776 - (33455475285 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082P08AtanUp - q11EdgeS005G005082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt47 : ((104511775372437850625588083877407159255056611848635230552682749920463086724625830153523113884254225681924290951313399190480083166874556579721801931272366138785 : Int) * 1099511627776 + (1 : Int) * ((1001 * 2 ^ 520 : Nat) : Int)) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanH0) + ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P08AtanUp - q11EdgeS005G005082P08AtanDown)) = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082P08AtanSeries.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb021695dc1f6b9
  have hBridge52 : q11EdgeS005G005082P08AtanSeries.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bcd5936d086c473
  have hInt53 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt54 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt55 : (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanH0) - ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanP6) / (13 : Rat))) = q11EdgeS005G005082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt58 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt59 : (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanH0) + ((q11EdgeS005G005082P08AtanDown * q11EdgeS005G005082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P08AtanUp - q11EdgeS005G005082P08AtanDown)) = q11EdgeS005G005082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_6e73a4d36bacbb1c : q11EdgeS005G005082P08AtanShifted.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88a5cb504b1f472d : q11EdgeS005G005082P08AtanShifted.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanShifted_exact : atanS q11EdgeS005G005082P08AtanReduced = q11EdgeS005G005082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P08AtanReduced q11EdgeS005G005082P08AtanRatio q11EdgeS005G005082P08AtanIndex q11EdgeS005G005082P08AtanSeries q11EdgeS005G005082P08AtanShifted
    q11EdgeS005G005082P08AtanIndex_exact q11EdgeS005G005082P08AtanRatio_exact q11EdgeS005G005082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P08AtanSeries.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_edb021695dc1f6b9
  have hBridge5 : q11EdgeS005G005082P08AtanSeries.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3bcd5936d086c473
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt8 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt9 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G005082P08AtanSeries.lo) = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : ((0 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) + (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * 1) * (((1001 * 2 ^ 520 : Nat) : Int) : Int) = (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * 1 * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G005082P08AtanSeries.hi) = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G005082P08AtanShifted.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e73a4d36bacbb1c
  have hBridge17 : q11EdgeS005G005082P08AtanShifted.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a5cb504b1f472d
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt20 : (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G005082P08AtanSeries.lo) = q11EdgeS005G005082P08AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt23 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt24 : (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G005082P08AtanSeries.hi) = q11EdgeS005G005082P08AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G005082P08AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_66176a5db2d5f363 : q11EdgeS005G005082P08AtanPositive.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_1a34df98cf9bbf45 : q11EdgeS005G005082P08AtanPositive.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P08AtanPositive_exact : atanP q11EdgeS005G005082P08AtanMagnitude = q11EdgeS005G005082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P08AtanMagnitude q11EdgeS005G005082P08AtanReduced q11EdgeS005G005082P08AtanShifted q11EdgeS005G005082P08AtanPositive
    q11EdgeS005G005082P08AtanReduced_exact q11EdgeS005G005082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P08AtanMagnitude = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (12322607824157704351 : Int) * 1 ≤ (1 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P08AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P08AtanShifted.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e73a4d36bacbb1c
  have hBridge10 : q11EdgeS005G005082P08AtanShifted.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88a5cb504b1f472d
  have hBridge11 : q11EdgeS005G005082P08AtanPositive.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66176a5db2d5f363
  have hBridge12 : q11EdgeS005G005082P08AtanPositive.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a34df98cf9bbf45
  have hInt13 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt14 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt15 : (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P08AtanShifted.lo = q11EdgeS005G005082P08AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt18 : (((1001 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt19 : (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) = (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P08AtanShifted.hi = q11EdgeS005G005082P08AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P08AtanValue_exact : atanI q11EdgeS005G005082P08AtanArgument = q11EdgeS005G005082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P08AtanArgument q11EdgeS005G005082P08AtanMagnitude q11EdgeS005G005082P08AtanPositive q11EdgeS005G005082P08AtanValue
    q11EdgeS005G005082P08AtanMagnitude_exact q11EdgeS005G005082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P08AtanArgument = N3.frac (12322607824157704351) (404981560470000000000) := by simp only [q11EdgeS005G005082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 404981560470000000000 ≤ (12322607824157704351 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P08AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P08AtanPositive.lo = N3.frac (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_66176a5db2d5f363
  have hBridge10 : q11EdgeS005G005082P08AtanPositive.hi = N3.frac (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961) (((1001 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a34df98cf9bbf45
  have hInt11 : 0 < ((1001 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt12 : (33445156239 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) ≤ (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 267783312115011652668192161651591263855413001183958836156496319363301185038678007422272765360763913340960818870302266665547971909598581089409682604545064042496 rfl
  have hInt13 : (104511775372437850615458435422212916954096585976402879722612259745403171559247064550268038923659836869697588531016972820525805949562006840141970506982815357535 : Int) * 1099511627776 < ((33445156239 : Int)+1) * ((1001 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 3168047916780358509680249188288646041387939366537765521245432641959063178251848846665068334790294091425175984981133902782031583084259599138783618555158022062079 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P08AtanPositive.lo) = N3.frac (33445156239) 1099511627776 := root129_rdn_cert (33445156239 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((1001 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 1001 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1000)
  have hInt16 : ((33445156241 : Int)-1) * ((1001 * 2 ^ 520 : Nat) : Int) < (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 267783323252677914437457316243104998140679261241868257358838841177375993059224081478308264783988702613843477334460388566421224227983924709690166444545064042495 rfl
  have hInt17 : (104511775375562720924454392101020138082079571320689577293490386042473102841210827264081699269994652091090846414444385948532611196392900003376769504863962604961 : Int) * 1099511627776 ≤ (33445156241 : Int) * ((1001 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 3168047905642692247910984033697132307102673106479856100043090120144988370231302772609032835367069302152293326516975780881158330765874255518503134715158022062080 rfl
  have hBridge18 : (rup q11EdgeS005G005082P08AtanPositive.hi) = N3.frac (33445156241) 1099511627776 := root129_rup_cert (33445156241 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P08AtanValue.lo = N3.frac (33445156239) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P08AtanValue.hi = N3.frac (33445156241) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (33445156239 : Int) * 1099511627776 = (33445156239 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P08AtanPositive.lo) = q11EdgeS005G005082P08AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (33445156241 : Int) * 1099511627776 = (33445156241 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P08AtanPositive.hi) = q11EdgeS005G005082P08AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P08 : EV := ⟨⟨((4866740557 : Rat) / 1099511627776), ((304171285 : Rat) / 68719476736)⟩, ⟨((282175266359 : Rat) / 2199023255552), ((282175266371 : Rat) / 2199023255552)⟩, ⟨((33445156239 : Rat) / 1099511627776), ((33445156241 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082P08AtU_exact : edge q11EdgeS005G005082P08U q11EdgeS005G005082Y = q11EdgeS005G005082P08 := by
  refine q11Edge082_exact q11EdgeS005G005082P08U q11EdgeS005G005082Y q11EdgeS005G005082P08LogArgument q11EdgeS005G005082P08AtanArgument q11EdgeS005G005082P08LogValue q11EdgeS005G005082P08AtanValue q11EdgeS005G005082P08
    q11EdgeS005G005082P08LogArgument_exact q11EdgeS005G005082P08AtanArgument_exact q11EdgeS005G005082P08LogValue_exact q11EdgeS005G005082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P08U = N3.frac (12322607824157704351) (356375797868763245000) := by simp only [q11EdgeS005G005082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (12322607824157704351 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P08U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P08LogValue.lo = N3.frac (282175266359) (1099511627776) := by simp only [q11EdgeS005G005082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P08LogValue.hi = N3.frac (282175266371) (1099511627776) := by simp only [q11EdgeS005G005082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (282175266359 : Int) * (2199023255552 : Int) = (282175266359 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.lo) = N3.frac (282175266359) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (282175266371 : Int) * (2199023255552 : Int) = (282175266371 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.hi) = N3.frac (282175266371) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P08AtanValue.lo = N3.frac (33445156239) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P08AtanValue.hi = N3.frac (33445156241) (1099511627776) := by simp only [q11EdgeS005G005082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((282175266359 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1916847989193 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.lo) - (1 : Rat)) = N3.frac (-1916847989193) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (12322607824157704351 : Int) * (-1916847989193 : Int) * (783678667229309254267819786240000 : Int) = (-23620566029350624514133337078743 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.lo) - (1 : Rat))) = N3.frac (-23620566029350624514133337078743) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (33445156239 : Int) * (612248958772897854896734208 : Int) = (21163549318489337925515625 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.lo) = N3.frac (21163549318489337925515625) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-23620566029350624514133337078743 : Int) * 612248958772897854896734208 + (21163549318489337925515625 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (3468777098315728030526662921257 : Int) * 783678667229309254267819786240000 * 612248958772897854896734208 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.lo)) = N3.frac (3468777098315728030526662921257) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((282175266371 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1916847989181 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1916847989181) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (12322607824157704351 : Int) * (-1916847989181 : Int) * (783678667229309254267819786240000 : Int) = (-23620566029202753220243444626531 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.hi) - (1 : Rat))) = N3.frac (-23620566029202753220243444626531) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (33445156241 : Int) * (612248958772897854896734208 : Int) = (21163549319754905301984375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.hi) = N3.frac (21163549319754905301984375) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-23620566029202753220243444626531 : Int) * 612248958772897854896734208 + (21163549319754905301984375 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (3468777100083525566296555373469 : Int) * 783678667229309254267819786240000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.hi)) = N3.frac (3468777100083525566296555373469) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt79 : (4866740557 : Int) * 783678667229309254267819786240000 ≤ (3468777098315728030526662921257 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (3468777098315728030526662921257 : Int) * 1099511627776 < ((4866740557 : Int)+1) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.lo))) = N3.frac (4866740557) 1099511627776 := root129_rdn_cert (4866740557 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt83 : ((4866740560 : Int)-1) * 783678667229309254267819786240000 < (3468777100083525566296555373469 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (3468777100083525566296555373469 : Int) * 1099511627776 ≤ (4866740560 : Int) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.hi))) = N3.frac (4866740560) 1099511627776 := root129_rup_cert (4866740560 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P08.g.lo = N3.frac (4866740557) (1099511627776) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (4866740557 : Int) * 1099511627776 = (4866740557 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.lo))) = q11EdgeS005G005082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P08.g.hi = N3.frac (304171285) (68719476736) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4866740560 : Int) * 68719476736 = (304171285 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P08AtanValue.hi))) = q11EdgeS005G005082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P08.l.lo = N3.frac (282175266359) (2199023255552) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (282175266359 : Int) * 2199023255552 = (282175266359 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.lo) = q11EdgeS005G005082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P08.l.hi = N3.frac (282175266371) (2199023255552) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (282175266371 : Int) * 2199023255552 = (282175266371 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P08LogValue.hi) = q11EdgeS005G005082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P08.a.lo = N3.frac (33445156239) (1099511627776) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (33445156239 : Int) * 1099511627776 = (33445156239 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P08AtanValue.lo = q11EdgeS005G005082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P08.a.hi = N3.frac (33445156241) (1099511627776) := by simp only [q11EdgeS005G005082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (33445156241 : Int) * 1099511627776 = (33445156241 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P08AtanValue.hi = q11EdgeS005G005082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P08_exact : edge (q11EdgeS005G005082X - pinnedEdge 8) q11EdgeS005G005082Y = q11EdgeS005G005082P08 := by
  rw [q11EdgeS005G005082P08U_exact]
  exact q11EdgeS005G005082P08AtU_exact

end Li2Lean.P0.Q11Data
end
