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

def q11EdgeS005G005082F04U : Rat := ((2061483445569546363101 : Rat) / 356375797868763245000)
def q11EdgeS005G005082F04LogArgument : Rat := ((4413724060678005089330623785611576134336201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082F04AtanArgument : Rat := ((2061483445569546363101 : Rat) / 404981560470000000000)
theorem q11EdgeS005G005082F04U_exact : q11EdgeS005G005082X + frequencyEdge 4 = q11EdgeS005G005082F04U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 4 = N3.frac (9) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 2 + (9 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (2061483445569546363101 : Int) * 356375797868763245000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X + frequencyEdge 4) = N3.frac (2061483445569546363101) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082F04U = N3.frac (2061483445569546363101) (356375797868763245000) := by simp only [q11EdgeS005G005082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (2061483445569546363101 : Int) * 356375797868763245000 = (2061483445569546363101 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X + frequencyEdge 4) = q11EdgeS005G005082F04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082F04LogArgument_exact : q11EdgeS005G005082F04U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082F04LogArgument := by
  have hBridge1 : q11EdgeS005G005082F04U = N3.frac (2061483445569546363101) (356375797868763245000) := by simp only [q11EdgeS005G005082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2061483445569546363101 : Int) * (2061483445569546363101 : Int) * (127003709306597597437112105862930025000000 : Int) = (4249713996357288822709723785611576134336201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04U * q11EdgeS005G005082F04U) = N3.frac (4249713996357288822709723785611576134336201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04U ^ 2) = (q11EdgeS005G005082F04U * q11EdgeS005G005082F04U) := pow_two q11EdgeS005G005082F04U
  have hBridge8 : (q11EdgeS005G005082F04U ^ 2) = N3.frac (4249713996357288822709723785611576134336201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((4249713996357288822709723785611576134336201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (4413724060678005089330623785611576134336201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082F04U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (4413724060678005089330623785611576134336201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082F04LogArgument = N3.frac (4413724060678005089330623785611576134336201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4413724060678005089330623785611576134336201 : Int) * 127003709306597597437112105862930025000000 = (4413724060678005089330623785611576134336201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082F04U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082F04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082F04AtanArgument_exact : q11EdgeS005G005082F04U / q11EdgeS005G005082Y = q11EdgeS005G005082F04AtanArgument := by
  have hBridge1 : q11EdgeS005G005082F04U = N3.frac (2061483445569546363101) (356375797868763245000) := by simp only [q11EdgeS005G005082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (2061483445569546363101 : Int) * 71275159573752649 * (404981560470000000000 : Int) = (2061483445569546363101 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F04U / q11EdgeS005G005082Y) = N3.frac (2061483445569546363101) (404981560470000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082F04AtanArgument = N3.frac (2061483445569546363101) (404981560470000000000) := by simp only [q11EdgeS005G005082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (2061483445569546363101 : Int) * 404981560470000000000 = (2061483445569546363101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F04U / q11EdgeS005G005082Y) = q11EdgeS005G005082F04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082F04LogK : Int := 5
def q11EdgeS005G005082F04LogDown : Rat := ((597047144455 : Rat) / 549755813888)
def q11EdgeS005G005082F04LogUp : Rat := ((1194094288911 : Rat) / 1099511627776)
def q11EdgeS005G005082F04LogY : Rat := ((47291330567 : Rat) / 1146802958343)
theorem q11EdgeS005G005082F04LogK_exact : logRed q11EdgeS005G005082F04LogArgument = q11EdgeS005G005082F04LogK := by
  have hBridge1 : q11EdgeS005G005082F04LogArgument = N3.frac (4413724060678005089330623785611576134336201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-9315554049659045975182029941792606896199 : Int) * 4413724060678005089330623785611576134336201 + (323740820421775251770596507771805372444631 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082F04LogArgument.num = (4413724060678005089330623785611576134336201 : Int) ∧ q11EdgeS005G005082F04LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (-9315554049659045975182029941792606896199) (323740820421775251770596507771805372444631) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 4413724060678005089330623785611576134336201 := by decide +kernel
  have hInt6 : (4413724060678005089330623785611576134336201 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 4413724060678005089330623785611576134336201 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 136 ≤ 127003709306597597437112105862930025000000 := by decide +kernel
  have hInt9 : (127003709306597597437112105862930025000000 : Nat) < 2 ^ (136 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 127003709306597597437112105862930025000000 = 136 := N3.log2 hInt8 hInt9
  have hBridge11 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt12 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge14 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (5 : Int) = (32 : Rat) := hBridge14
  have hBridge16 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge15.trans hBridge11
  have hInt17 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4064118697811123117987587387613760800000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4413724060678005089330623785611576134336201 : Int) * 1 * (4064118697811123117987587387613760800000000 : Int) = (4413724060678005089330623785611576134336201 : Int) * 127003709306597597437112105862930025000000 * (32 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F04LogArgument / pow2z (5 : Int)) = N3.frac (4413724060678005089330623785611576134336201) (4064118697811123117987587387613760800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (4064118697811123117987587387613760800000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (4413724060678005089330623785611576134336201 : Int) * 3 ≤ (4 : Int) * 4064118697811123117987587387613760800000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082F04LogArgument / pow2z (5 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (4064118697811123117987587387613760800000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 4064118697811123117987587387613760800000000 ≤ (4413724060678005089330623785611576134336201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082F04LogArgument / pow2z (5 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (141 : Int) - 136 = 5 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082F04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082F04LogArgument.den : Int) = 5 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 4413724060678005089330623785611576134336201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 5
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082F04LogArgument (5) he hBridge42 hBridge46
theorem q11EdgeS005G005082F04LogDown_exact : rdn (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK) = q11EdgeS005G005082F04LogDown := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogArgument = N3.frac (4413724060678005089330623785611576134336201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4064118697811123117987587387613760800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4413724060678005089330623785611576134336201 : Int) * 1 * (4064118697811123117987587387613760800000000 : Int) = (4413724060678005089330623785611576134336201 : Int) * 127003709306597597437112105862930025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK) = N3.frac (4413724060678005089330623785611576134336201) (4064118697811123117987587387613760800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4064118697811123117987587387613760800000000 : Nat) := by decide +kernel
  have hInt17 : (1194094288910 : Int) * 4064118697811123117987587387613760800000000 ≤ (4413724060678005089330623785611576134336201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4413724060678005089330623785611576134336201 : Int) * 1099511627776 < ((1194094288910 : Int)+1) * 4064118697811123117987587387613760800000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK)) = N3.frac (1194094288910) 1099511627776 := root129_rdn_cert (1194094288910 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F04LogDown = N3.frac (597047144455) (549755813888) := by simp only [q11EdgeS005G005082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1194094288910 : Int) * 549755813888 = (597047144455 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK)) = q11EdgeS005G005082F04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F04LogUp_exact : rup (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK) = q11EdgeS005G005082F04LogUp := by
  have hBridge1 : (32 : Rat) = N3.frac (32) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (32 : Int)
  have hInt2 : 0 ≤ (5 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 5) = 32 := by decide +kernel
  have hBridge4 : pow2z (5 : Int) = (32 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (5 : Int) = (32 : Rat) := hBridge4
  have hBridge6 : pow2z (5 : Int) = N3.frac (32) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082F04LogK = pow2z (5 : Int) := by simp only [q11EdgeS005G005082F04LogK]
  have hBridge8 : pow2z q11EdgeS005G005082F04LogK = N3.frac (32) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogArgument = N3.frac (4413724060678005089330623785611576134336201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4064118697811123117987587387613760800000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4413724060678005089330623785611576134336201 : Int) * 1 * (4064118697811123117987587387613760800000000 : Int) = (4413724060678005089330623785611576134336201 : Int) * 127003709306597597437112105862930025000000 * (32 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK) = N3.frac (4413724060678005089330623785611576134336201) (4064118697811123117987587387613760800000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (4064118697811123117987587387613760800000000 : Nat) := by decide +kernel
  have hInt17 : ((1194094288911 : Int)-1) * 4064118697811123117987587387613760800000000 < (4413724060678005089330623785611576134336201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (4413724060678005089330623785611576134336201 : Int) * 1099511627776 ≤ (1194094288911 : Int) * 4064118697811123117987587387613760800000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK)) = N3.frac (1194094288911) 1099511627776 := root129_rup_cert (1194094288911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082F04LogUp = N3.frac (1194094288911) (1099511627776) := by simp only [q11EdgeS005G005082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1194094288911 : Int) * 1099511627776 = (1194094288911 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082F04LogArgument / pow2z q11EdgeS005G005082F04LogK)) = q11EdgeS005G005082F04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082F04LogY_exact : logCoordinate q11EdgeS005G005082F04LogDown = q11EdgeS005G005082F04LogY := by
  have hBridge1 : q11EdgeS005G005082F04LogDown = N3.frac (597047144455) (549755813888) := by simp only [q11EdgeS005G005082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((597047144455 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (47291330567 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082F04LogDown - (1 : Rat)) = N3.frac (47291330567) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((597047144455 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1146802958343 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082F04LogDown + (1 : Rat)) = N3.frac (1146802958343) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (47291330567 : Int) * 549755813888 * (1146802958343 : Int) = (47291330567 : Int) * 549755813888 * (1146802958343 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082F04LogDown - (1 : Rat)) / (q11EdgeS005G005082F04LogDown + (1 : Rat))) = N3.frac (47291330567) (1146802958343) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082F04LogDown = ((q11EdgeS005G005082F04LogDown - (1 : Rat)) / (q11EdgeS005G005082F04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082F04LogDown = N3.frac (47291330567) (1146802958343) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (47291330567 : Int) * 1146802958343 = (47291330567 : Int) * 1146802958343 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082F04LogDown = q11EdgeS005G005082F04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082F04LogH0 : Rat := ((216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764 : Rat) / 216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695)
def q11EdgeS005G005082F04LogH1 : Rat := ((54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221 : Rat) / 164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055)
def q11EdgeS005G005082F04LogH2 : Rat := ((25052635162531083288545355563989231783569968352806441894624549722568088224 : Rat) / 125111006257227495713363992642962987458605795888472642030222526870945094695)
def q11EdgeS005G005082F04LogH3 : Rat := ((2721602508378612976963110242923278303615208270513 : Rat) / 19026018012121213007714976617913528934692488423211)
def q11EdgeS005G005082F04LogH4 : Rat := ((1609650611936444215915060 : Rat) / 14466727277906822526362139)
def q11EdgeS005G005082F04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F04LogP1 : Rat := ((2236469946797268541489 : Rat) / 1315157025264256593305649)
def q11EdgeS005G005082F04LogP2 : Rat := ((5001797822927377180498442306435997314337121 : Rat) / 1729638001101928455246816056173957175881135311201)
def q11EdgeS005G005082F04LogP3 : Rat := ((11186370510933084859899149007223204557740326805194143528521313169 : Rat) / 2274745568313227194788436229872054317429196288881320764185864124926274449)
def q11EdgeS005G005082F04LogP4 : Rat := ((25017981461441050008039247640357696339817589195661226334323656563391234297099638568641 : Rat) / 2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401)
def q11EdgeS005G005082F04LogP5 : Rat := ((55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449 : Rat) / 3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249)
def q11EdgeS005G005082F04LogP6 : Rat := ((125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561 : Rat) / 5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601)
theorem q11EdgeS005G005082F04LogH6_exact : hsum (q11EdgeS005G005082F04LogY ^ 2) 6 0 = q11EdgeS005G005082F04LogH6 := by
  have hBridge1 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge8 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082F04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082F04LogH5_exact : hsum (q11EdgeS005G005082F04LogY ^ 2) 5 1 = q11EdgeS005G005082F04LogH5 := by
  have hBridge1 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge8 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2236469946797268541489 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1315157025264256593305649 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH6)) = q11EdgeS005G005082F04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 5 0 q11EdgeS005G005082F04LogH6 q11EdgeS005G005082F04LogH5 q11EdgeS005G005082F04LogH6_exact hBridge32
theorem q11EdgeS005G005082F04LogH4_exact : hsum (q11EdgeS005G005082F04LogY ^ 2) 4 2 = q11EdgeS005G005082F04LogH4 := by
  have hBridge1 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge8 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogH4 = N3.frac (1609650611936444215915060) (14466727277906822526362139) := by simp only [q11EdgeS005G005082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (14466727277906822526362139 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2236469946797268541489 : Int) * (1 : Int) * (14466727277906822526362139 : Int) = (2236469946797268541489 : Int) * 1315157025264256593305649 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH5) = N3.frac (2236469946797268541489) (14466727277906822526362139) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14466727277906822526362139 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14466727277906822526362139 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 14466727277906822526362139 + (2236469946797268541489 : Int) * 9) * (14466727277906822526362139 : Int) = (1609650611936444215915060 : Int) * 9 * 14466727277906822526362139 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH5)) = N3.frac (1609650611936444215915060) (14466727277906822526362139) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14466727277906822526362139 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14466727277906822526362139 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1609650611936444215915060 : Int) * 14466727277906822526362139 = (1609650611936444215915060 : Int) * 14466727277906822526362139 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH5)) = q11EdgeS005G005082F04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 4 1 q11EdgeS005G005082F04LogH5 q11EdgeS005G005082F04LogH4 q11EdgeS005G005082F04LogH5_exact hBridge32
theorem q11EdgeS005G005082F04LogH3_exact : hsum (q11EdgeS005G005082F04LogY ^ 2) 3 3 = q11EdgeS005G005082F04LogH3 := by
  have hBridge1 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge8 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogH3 = N3.frac (2721602508378612976963110242923278303615208270513) (19026018012121213007714976617913528934692488423211) := by simp only [q11EdgeS005G005082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F04LogH4 = N3.frac (1609650611936444215915060) (14466727277906822526362139) := by simp only [q11EdgeS005G005082F04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14466727277906822526362139 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (19026018012121213007714976617913528934692488423211 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2236469946797268541489 : Int) * (1609650611936444215915060 : Int) * (19026018012121213007714976617913528934692488423211 : Int) = (3599935218439690146685011792774170087709924340 : Int) * 1315157025264256593305649 * 14466727277906822526362139 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH4) = N3.frac (3599935218439690146685011792774170087709924340) (19026018012121213007714976617913528934692488423211) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (19026018012121213007714976617913528934692488423211 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (19026018012121213007714976617913528934692488423211 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 19026018012121213007714976617913528934692488423211 + (3599935218439690146685011792774170087709924340 : Int) * 7) * (19026018012121213007714976617913528934692488423211 : Int) = (2721602508378612976963110242923278303615208270513 : Int) * 7 * 19026018012121213007714976617913528934692488423211 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH4)) = N3.frac (2721602508378612976963110242923278303615208270513) (19026018012121213007714976617913528934692488423211) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (19026018012121213007714976617913528934692488423211 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19026018012121213007714976617913528934692488423211 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2721602508378612976963110242923278303615208270513 : Int) * 19026018012121213007714976617913528934692488423211 = (2721602508378612976963110242923278303615208270513 : Int) * 19026018012121213007714976617913528934692488423211 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH4)) = q11EdgeS005G005082F04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 3 2 q11EdgeS005G005082F04LogH4 q11EdgeS005G005082F04LogH3 q11EdgeS005G005082F04LogH4_exact hBridge32
theorem q11EdgeS005G005082F04LogH2_exact : hsum (q11EdgeS005G005082F04LogY ^ 2) 2 4 = q11EdgeS005G005082F04LogH2 := by
  have hBridge1 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge8 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogH2 = N3.frac (25052635162531083288545355563989231783569968352806441894624549722568088224) (125111006257227495713363992642962987458605795888472642030222526870945094695) := by simp only [q11EdgeS005G005082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F04LogH3 = N3.frac (2721602508378612976963110242923278303615208270513) (19026018012121213007714976617913528934692488423211) := by simp only [q11EdgeS005G005082F04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (19026018012121213007714976617913528934692488423211 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25022201251445499142672798528592597491721159177694528406044505374189018939 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2236469946797268541489 : Int) * (2721602508378612976963110242923278303615208270513 : Int) * (25022201251445499142672798528592597491721159177694528406044505374189018939 : Int) = (6086782217116829174511407079326858369761835022382697716008869675813857 : Int) * 1315157025264256593305649 * 19026018012121213007714976617913528934692488423211 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH3) = N3.frac (6086782217116829174511407079326858369761835022382697716008869675813857) (25022201251445499142672798528592597491721159177694528406044505374189018939) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (25022201251445499142672798528592597491721159177694528406044505374189018939 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (125111006257227495713363992642962987458605795888472642030222526870945094695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 25022201251445499142672798528592597491721159177694528406044505374189018939 + (6086782217116829174511407079326858369761835022382697716008869675813857 : Int) * 5) * (125111006257227495713363992642962987458605795888472642030222526870945094695 : Int) = (25052635162531083288545355563989231783569968352806441894624549722568088224 : Int) * 5 * 25022201251445499142672798528592597491721159177694528406044505374189018939 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH3)) = N3.frac (25052635162531083288545355563989231783569968352806441894624549722568088224) (125111006257227495713363992642962987458605795888472642030222526870945094695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (125111006257227495713363992642962987458605795888472642030222526870945094695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (125111006257227495713363992642962987458605795888472642030222526870945094695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (25052635162531083288545355563989231783569968352806441894624549722568088224 : Int) * 125111006257227495713363992642962987458605795888472642030222526870945094695 = (25052635162531083288545355563989231783569968352806441894624549722568088224 : Int) * 125111006257227495713363992642962987458605795888472642030222526870945094695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH3)) = q11EdgeS005G005082F04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 2 3 q11EdgeS005G005082F04LogH3 q11EdgeS005G005082F04LogH2 q11EdgeS005G005082F04LogH3_exact hBridge32
theorem q11EdgeS005G005082F04LogH1_exact : hsum (q11EdgeS005G005082F04LogY ^ 2) 1 5 = q11EdgeS005G005082F04LogH1 := by
  have hBridge1 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge8 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogH1 = N3.frac (54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221) (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055) := by simp only [q11EdgeS005G005082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F04LogH2 = N3.frac (25052635162531083288545355563989231783569968352806441894624549722568088224) (125111006257227495713363992642962987458605795888472642030222526870945094695) := by simp only [q11EdgeS005G005082F04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (125111006257227495713363992642962987458605795888472642030222526870945094695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2236469946797268541489 : Int) * (25052635162531083288545355563989231783569968352806441894624549722568088224 : Int) * (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) = (56029465629077270962141727011831534122508816643811122834746984117557107838217735189843556325536 : Int) * 1315157025264256593305649 * 125111006257227495713363992642962987458605795888472642030222526870945094695 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH2) = N3.frac (56029465629077270962141727011831534122508816643811122834746984117557107838217735189843556325536) (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 + (56029465629077270962141727011831534122508816643811122834746984117557107838217735189843556325536 : Int) * 3) * (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) = (54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221 : Int) * 3 * 164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH2)) = N3.frac (54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221) (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221 : Int) * 164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 = (54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221 : Int) * 164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH2)) = q11EdgeS005G005082F04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 1 4 q11EdgeS005G005082F04LogH2 q11EdgeS005G005082F04LogH1 q11EdgeS005G005082F04LogH2_exact hBridge32
theorem q11EdgeS005G005082F04LogH0_exact : hsum (q11EdgeS005G005082F04LogY ^ 2) 0 6 = q11EdgeS005G005082F04LogH0 := by
  have hBridge1 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge8 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082F04LogH0 = N3.frac (216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764) (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695) := by simp only [q11EdgeS005G005082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082F04LogH1 = N3.frac (54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221) (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055) := by simp only [q11EdgeS005G005082F04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2236469946797268541489 : Int) * (54902902404653446040683713360709194825180097032204745120046083581352787849198840703436700684136221 : Int) * (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) = (122788691219950919538992782034258437379823173366832588872190602668583687321418914257372480998246922380789599396466173069 : Int) * 1315157025264256593305649 * 164540618817073106309164714901092089873172764646682801991634009791705692224081868904740571383432055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH1) = N3.frac (122788691219950919538992782034258437379823173366832588872190602668583687321418914257372480998246922380789599396466173069) (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 + (122788691219950919538992782034258437379823173366832588872190602668583687321418914257372480998246922380789599396466173069 : Int) * 1) * (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) = (216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764 : Int) * 1 * 216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH1)) = N3.frac (216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764) (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764 : Int) * 216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 = (216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764 : Int) * 216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082F04LogY ^ 2) * q11EdgeS005G005082F04LogH1)) = q11EdgeS005G005082F04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 0 5 q11EdgeS005G005082F04LogH1 q11EdgeS005G005082F04LogH0 q11EdgeS005G005082F04LogH1_exact hBridge32
theorem q11EdgeS005G005082F04LogP0_exact : (q11EdgeS005G005082F04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F04LogP0 := by
  have hBridge1 : q11EdgeS005G005082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082F04LogP1_exact : (q11EdgeS005G005082F04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F04LogP1 := by
  have hBridge1 : q11EdgeS005G005082F04LogP1 = N3.frac (2236469946797268541489) (1315157025264256593305649) := by simp only [q11EdgeS005G005082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge10 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (2236469946797268541489 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1 * 1315157025264256593305649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogP0 * (q11EdgeS005G005082F04LogY ^ 2)) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2236469946797268541489 : Int) * 1315157025264256593305649 = (2236469946797268541489 : Int) * 1315157025264256593305649 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F04LogP0 * (q11EdgeS005G005082F04LogY ^ 2)) = q11EdgeS005G005082F04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 0 q11EdgeS005G005082F04LogP0 q11EdgeS005G005082F04LogP1 q11EdgeS005G005082F04LogP0_exact hBridge19
theorem q11EdgeS005G005082F04LogP2_exact : (q11EdgeS005G005082F04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F04LogP2 := by
  have hBridge1 : q11EdgeS005G005082F04LogP2 = N3.frac (5001797822927377180498442306435997314337121) (1729638001101928455246816056173957175881135311201) := by simp only [q11EdgeS005G005082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F04LogP1 = N3.frac (2236469946797268541489) (1315157025264256593305649) := by simp only [q11EdgeS005G005082F04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge10 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge9.trans hBridge8
  have hInt11 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1729638001101928455246816056173957175881135311201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2236469946797268541489 : Int) * (2236469946797268541489 : Int) * (1729638001101928455246816056173957175881135311201 : Int) = (5001797822927377180498442306435997314337121 : Int) * 1315157025264256593305649 * 1315157025264256593305649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogP1 * (q11EdgeS005G005082F04LogY ^ 2)) = N3.frac (5001797822927377180498442306435997314337121) (1729638001101928455246816056173957175881135311201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1729638001101928455246816056173957175881135311201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1729638001101928455246816056173957175881135311201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (5001797822927377180498442306435997314337121 : Int) * 1729638001101928455246816056173957175881135311201 = (5001797822927377180498442306435997314337121 : Int) * 1729638001101928455246816056173957175881135311201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F04LogP1 * (q11EdgeS005G005082F04LogY ^ 2)) = q11EdgeS005G005082F04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 1 q11EdgeS005G005082F04LogP1 q11EdgeS005G005082F04LogP2 q11EdgeS005G005082F04LogP1_exact hBridge19
theorem q11EdgeS005G005082F04LogP3_exact : (q11EdgeS005G005082F04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F04LogP3 := by
  have hBridge1 : q11EdgeS005G005082F04LogP3 = N3.frac (11186370510933084859899149007223204557740326805194143528521313169) (2274745568313227194788436229872054317429196288881320764185864124926274449) := by simp only [q11EdgeS005G005082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F04LogP2 = N3.frac (5001797822927377180498442306435997314337121) (1729638001101928455246816056173957175881135311201) := by simp only [q11EdgeS005G005082F04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge10 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge9.trans hBridge8
  have hInt11 : (1729638001101928455246816056173957175881135311201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2274745568313227194788436229872054317429196288881320764185864124926274449 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5001797822927377180498442306435997314337121 : Int) * (2236469946797268541489 : Int) * (2274745568313227194788436229872054317429196288881320764185864124926274449 : Int) = (11186370510933084859899149007223204557740326805194143528521313169 : Int) * 1729638001101928455246816056173957175881135311201 * 1315157025264256593305649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogP2 * (q11EdgeS005G005082F04LogY ^ 2)) = N3.frac (11186370510933084859899149007223204557740326805194143528521313169) (2274745568313227194788436229872054317429196288881320764185864124926274449) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2274745568313227194788436229872054317429196288881320764185864124926274449 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2274745568313227194788436229872054317429196288881320764185864124926274449 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (11186370510933084859899149007223204557740326805194143528521313169 : Int) * 2274745568313227194788436229872054317429196288881320764185864124926274449 = (11186370510933084859899149007223204557740326805194143528521313169 : Int) * 2274745568313227194788436229872054317429196288881320764185864124926274449 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F04LogP2 * (q11EdgeS005G005082F04LogY ^ 2)) = q11EdgeS005G005082F04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 2 q11EdgeS005G005082F04LogP2 q11EdgeS005G005082F04LogP3 q11EdgeS005G005082F04LogP2_exact hBridge19
theorem q11EdgeS005G005082F04LogP4_exact : (q11EdgeS005G005082F04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F04LogP4 := by
  have hBridge1 : q11EdgeS005G005082F04LogP4 = N3.frac (25017981461441050008039247640357696339817589195661226334323656563391234297099638568641) (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401) := by simp only [q11EdgeS005G005082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F04LogP3 = N3.frac (11186370510933084859899149007223204557740326805194143528521313169) (2274745568313227194788436229872054317429196288881320764185864124926274449) := by simp only [q11EdgeS005G005082F04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge10 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge9.trans hBridge8
  have hInt11 : (2274745568313227194788436229872054317429196288881320764185864124926274449 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11186370510933084859899149007223204557740326805194143528521313169 : Int) * (2236469946797268541489 : Int) * (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 : Int) = (25017981461441050008039247640357696339817589195661226334323656563391234297099638568641 : Int) * 2274745568313227194788436229872054317429196288881320764185864124926274449 * 1315157025264256593305649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogP3 * (q11EdgeS005G005082F04LogY ^ 2)) = N3.frac (25017981461441050008039247640357696339817589195661226334323656563391234297099638568641) (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (25017981461441050008039247640357696339817589195661226334323656563391234297099638568641 : Int) * 2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 = (25017981461441050008039247640357696339817589195661226334323656563391234297099638568641 : Int) * 2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F04LogP3 * (q11EdgeS005G005082F04LogY ^ 2)) = q11EdgeS005G005082F04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 3 q11EdgeS005G005082F04LogP3 q11EdgeS005G005082F04LogP4 q11EdgeS005G005082F04LogP3_exact hBridge19
theorem q11EdgeS005G005082F04LogP5_exact : (q11EdgeS005G005082F04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F04LogP5 := by
  have hBridge1 : q11EdgeS005G005082F04LogP5 = N3.frac (55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449) (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249) := by simp only [q11EdgeS005G005082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F04LogP4 = N3.frac (25017981461441050008039247640357696339817589195661226334323656563391234297099638568641) (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401) := by simp only [q11EdgeS005G005082F04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge10 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge9.trans hBridge8
  have hInt11 : (2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (25017981461441050008039247640357696339817589195661226334323656563391234297099638568641 : Int) * (2236469946797268541489 : Int) * (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 : Int) = (55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449 : Int) * 2991647614855874660166631180019856179512232084485141854393345632576467131346943070995283116062401 * 1315157025264256593305649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogP4 * (q11EdgeS005G005082F04LogY ^ 2)) = N3.frac (55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449) (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449 : Int) * 3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 = (55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449 : Int) * 3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F04LogP4 * (q11EdgeS005G005082F04LogY ^ 2)) = q11EdgeS005G005082F04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 4 q11EdgeS005G005082F04LogP4 q11EdgeS005G005082F04LogP5 q11EdgeS005G005082F04LogP4_exact hBridge19
theorem q11EdgeS005G005082F04LogP6_exact : (q11EdgeS005G005082F04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F04LogP6 := by
  have hBridge1 : q11EdgeS005G005082F04LogP6 = N3.frac (125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561) (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601) := by simp only [q11EdgeS005G005082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082F04LogP5 = N3.frac (55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449) (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249) := by simp only [q11EdgeS005G005082F04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge10 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge9.trans hBridge8
  have hInt11 : (3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (55951963668044115784424782368173567244693106733372969348551596707365478912872048065964157507915461682846449 : Int) * (2236469946797268541489 : Int) * (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 : Int) = (125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561 : Int) * 3934486377792760528910416392550903495900060619230815691810001591890496318862088607452111611088589451544735952801149803249 * 1315157025264256593305649 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082F04LogP5 * (q11EdgeS005G005082F04LogY ^ 2)) = N3.frac (125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561) (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561 : Int) * 5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 = (125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561 : Int) * 5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082F04LogP5 * (q11EdgeS005G005082F04LogY ^ 2)) = q11EdgeS005G005082F04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04LogY ^ 2) 5 q11EdgeS005G005082F04LogP5 q11EdgeS005G005082F04LogP6 q11EdgeS005G005082F04LogP5_exact hBridge19
def q11EdgeS005G005082F04LogPositive : QI := ⟨((3901350684289 : Rat) / 1099511627776), ((3901350684291 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082F04LogPositive_exact : logPos q11EdgeS005G005082F04LogArgument q11EdgeS005G005082F04LogK = q11EdgeS005G005082F04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082F04LogArgument q11EdgeS005G005082F04LogK q11EdgeS005G005082F04LogDown q11EdgeS005G005082F04LogUp q11EdgeS005G005082F04LogY q11EdgeS005G005082F04LogH0 q11EdgeS005G005082F04LogP6 q11EdgeS005G005082F04LogPositive
    q11EdgeS005G005082F04LogDown_exact q11EdgeS005G005082F04LogUp_exact q11EdgeS005G005082F04LogY_exact q11EdgeS005G005082F04LogH0_exact q11EdgeS005G005082F04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F04LogDown = N3.frac (597047144455) (549755813888) := by simp only [q11EdgeS005G005082F04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F04LogUp = N3.frac (1194094288911) (1099511627776) := by simp only [q11EdgeS005G005082F04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F04LogY = N3.frac (47291330567) (1146802958343) := by simp only [q11EdgeS005G005082F04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082F04LogH0 = N3.frac (216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764) (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695) := by simp only [q11EdgeS005G005082F04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F04LogP6 = N3.frac (125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561) (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601) := by simp only [q11EdgeS005G005082F04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (597047144455 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082F04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (1146802958343 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 1146802958343 ≤ (47291330567 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G005082F04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (47291330567 : Int) * (216519539469821780009611894372333950711883157231061695638422278156645881224736292324123511090870666757341267003459705351764 : Int) * (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 : Int) = (10239497115281945719010908534137131842432751363693775048808170062643163776958022817702069671535055477465123831891222458454690340570188 : Int) * 1146802958343 * 216396750778601829090072901590299692274503334057694863049550087553977297537414873409866138609872419834960477404063239178695 := by decide +kernel
  have hBridge21 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0) = N3.frac (10239497115281945719010908534137131842432751363693775048808170062643163776958022817702069671535055477465123831891222458454690340570188) (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (10239497115281945719010908534137131842432751363693775048808170062643163776958022817702069671535055477465123831891222458454690340570188 : Int) * (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 : Int) = (20478994230563891438021817068274263684865502727387550097616340125286327553916045635404139343070110954930247663782444916909380681140376 : Int) * 1 * 248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) = N3.frac (20478994230563891438021817068274263684865502727387550097616340125286327553916045635404139343070110954930247663782444916909380681140376) (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (5934094522812386058433696245297273688647639466160763805037152708039318242903548912545627347332509201965314434979506491697106944124267088261808211293448743143 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (47291330567 : Int) * (125134885207873326021077291412767879435866144572537618737543317140312284408078498159529746849290734281287096029916807884172822561 : Int) * (5934094522812386058433696245297273688647639466160763805037152708039318242903548912545627347332509201965314434979506491697106944124267088261808211293448743143 : Int) = (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087 : Int) * 1146802958343 * 5174467400560666970342247298659202503737815618172387943913921822371897873871710001124387418040514260321098721555067379067327826951919706870253601 := by decide +kernel
  have hBridge31 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) = N3.frac (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087) (5934094522812386058433696245297273688647639466160763805037152708039318242903548912545627347332509201965314434979506491697106944124267088261808211293448743143) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1146802958343 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (47291330567 : Int) * (47291330567 : Int) * (1315157025264256593305649 : Int) = (2236469946797268541489 : Int) * 1146802958343 * 1146802958343 := by decide +kernel
  have hBridge36 : (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) = N3.frac (2236469946797268541489) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G005082F04LogY ^ 2) = (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogY) := pow_two q11EdgeS005G005082F04LogY
  have hBridge38 : (q11EdgeS005G005082F04LogY ^ 2) = N3.frac (2236469946797268541489) (1315157025264256593305649) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 1315157025264256593305649 - (2236469946797268541489 : Int) * 1) * (1315157025264256593305649 : Int) = (1312920555317459324764160 : Int) * 1 * 1315157025264256593305649 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2)) = N3.frac (1312920555317459324764160) (1315157025264256593305649) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (5934094522812386058433696245297273688647639466160763805037152708039318242903548912545627347332509201965314434979506491697106944124267088261808211293448743143 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1315157025264256593305649 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (5924003390113568188109875402839360998596979431874578688088570657631683004901694278865000986731730108426932515452377368071292255663061401857436831678851973120 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1312920555317459324764160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087 : Int) * 1315157025264256593305649 * (5924003390113568188109875402839360998596979431874578688088570657631683004901694278865000986731730108426932515452377368071292255663061401857436831678851973120 : Int) = (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087 : Int) * 5934094522812386058433696245297273688647639466160763805037152708039318242903548912545627347332509201965314434979506491697106944124267088261808211293448743143 * (1312920555317459324764160 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))) = N3.frac (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087) (5924003390113568188109875402839360998596979431874578688088570657631683004901694278865000986731730108426932515452377368071292255663061401857436831678851973120) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (5924003390113568188109875402839360998596979431874578688088570657631683004901694278865000986731730108426932515452377368071292255663061401857436831678851973120 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087 : Int) * (2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 : Int) = (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087 : Int) * 1 * 5924003390113568188109875402839360998596979431874578688088570657631683004901694278865000986731730108426932515452377368071292255663061401857436831678851973120 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2)))) = N3.frac (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087) (2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge60 : (q11EdgeS005G005082F04LogK : Rat) = (5 : Rat) := by simp only [q11EdgeS005G005082F04LogK, Int.cast_ofNat]
  have hBridge61 : (q11EdgeS005G005082F04LogK : Rat) = N3.frac (5) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (5 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G005082F04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1194094288911 : Int) * 549755813888 - (597047144455 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge70 : (q11EdgeS005G005082F04LogUp - q11EdgeS005G005082F04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1194094288910 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (597047144455 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 549755813888 * (1194094288910 : Int) = (1 : Int) * 1099511627776 * (597047144455 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G005082F04LogUp - q11EdgeS005G005082F04LogDown) / q11EdgeS005G005082F04LogDown) = N3.frac (1) (1194094288910) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (10860672881874875011534771571872161830761128958436727594829046205658085508986439511252501809008171865449376278329358508130702468715612570071967524744561950720 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((20478994230563891438021817068274263684865502727387550097616340125286327553916045635404139343070110954930247663782444916909380681140376 : Int) * 2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 - (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087 : Int) * 248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385) * (10860672881874875011534771571872161830761128958436727594829046205658085508986439511252501809008171865449376278329358508130702468715612570071967524744561950720 : Int) = (896243082584499644636460637071121982755884417522723448196999162490658139416735256694096724950011982068913661020615832495541700189492753708142258516684543153 : Int) * 248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 * 2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) = N3.frac (896243082584499644636460637071121982755884417522723448196999162490658139416735256694096724950011982068913661020615832495541700189492753708142258516684543153) (10860672881874875011534771571872161830761128958436727594829046205658085508986439511252501809008171865449376278329358508130702468715612570071967524744561950720) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (5 : Int) * (693147180559945309417 : Int) * (200000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G005082F04LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (10860672881874875011534771571872161830761128958436727594829046205658085508986439511252501809008171865449376278329358508130702468715612570071967524744561950720 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (207150895726678371649451667249148594489309863251432945152836727250253400974015035843896900348819196042048955504023714220632600187599421884002066130534400000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((896243082584499644636460637071121982755884417522723448196999162490658139416735256694096724950011982068913661020615832495541700189492753708142258516684543153 : Int) * 200000000000000000000 + (693147180559945309417 : Int) * 10860672881874875011534771571872161830761128958436727594829046205658085508986439511252501809008171865449376278329358508130702468715612570071967524744561950720) * (207150895726678371649451667249148594489309863251432945152836727250253400974015035843896900348819196042048955504023714220632600187599421884002066130534400000000000000000000 : Int) = (735024776799423741659482430821763973418547037597230641715185943388292897175061107944614891818461580330447231804616758302469672137978680589875658193516988249639159677890349 : Int) * 10860672881874875011534771571872161830761128958436727594829046205658085508986439511252501809008171865449376278329358508130702468715612570071967524744561950720 * 200000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) + ((q11EdgeS005G005082F04LogK : Rat) * L2.lo)) = N3.frac (735024776799423741659482430821763973418547037597230641715185943388292897175061107944614891818461580330447231804616758302469672137978680589875658193516988249639159677890349) (207150895726678371649451667249148594489309863251432945152836727250253400974015035843896900348819196042048955504023714220632600187599421884002066130534400000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((20478994230563891438021817068274263684865502727387550097616340125286327553916045635404139343070110954930247663782444916909380681140376 : Int) * 2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 + (5917795221829135971924528997658196230841147318943689437760174224364225363553360181747222359519634844386507220582269083159848799089686522087 : Int) * 248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385) * (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 : Int) = (2688729247753499064100876791454357330607291201048487423096238504233142048974038706095248173023959944645632892493814073989783953378398090641100355523157115373 : Int) * 248164433968713466221766479357293596452362965928381255188418279002055829511767705554963335721423784612536787303463327658782607618102385 * 2962001695056784094054937701419680499298489715937289344044285328815841502450847139432500493365865054213466257726188684035646127831530700928718415839425986560 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) = N3.frac (2688729247753499064100876791454357330607291201048487423096238504233142048974038706095248173023959944645632892493814073989783953378398090641100355523157115373) (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1194094288910 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((2688729247753499064100876791454357330607291201048487423096238504233142048974038706095248173023959944645632892493814073989783953378398090641100355523157115373 : Int) * 1194094288910 + (1 : Int) * 32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160) * (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 : Int) = (2688729247780785032175781772564559896039320259501815309447187874326036431726868998690939537952152586115139035763379348436255198686041061441570120672714899949 : Int) * 32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 * 1194094288910 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) + ((q11EdgeS005G005082F04LogUp - q11EdgeS005G005082F04LogDown) / q11EdgeS005G005082F04LogDown)) = N3.frac (2688729247780785032175781772564559896039320259501815309447187874326036431726868998690939537952152586115139035763379348436255198686041061441570120672714899949) (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (5 : Int) * (693147180559945309418 : Int) * (100000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G005082F04LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (621452687180035114948355001747445783467929589754298835458510181750760202922045107531690701046457588126146866512071142661897800562798265652006198391603200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((2688729247780785032175781772564559896039320259501815309447187874326036431726868998690939537952152586115139035763379348436255198686041061441570120672714899949 : Int) * 100000000000000000000 + (346573590279972654709 : Int) * 32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160) * (621452687180035114948355001747445783467929589754298835458510181750760202922045107531690701046457588126146866512071142661897800562798265652006198391603200000000000000000000 : Int) = (2205074330398791666003786608920738489182351023766418170879154771564083192246143920332210471463245177098542042929655603828371745720967733853731586590617864220983967545160313 : Int) * 32582018645624625034604314715616485492283386875310182784487138616974256526959318533757505427024515596348128834988075524392107406146837710215902574233685852160 * 100000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) + ((q11EdgeS005G005082F04LogUp - q11EdgeS005G005082F04LogDown) / q11EdgeS005G005082F04LogDown)) + ((q11EdgeS005G005082F04LogK : Rat) * L2.hi)) = N3.frac (2205074330398791666003786608920738489182351023766418170879154771564083192246143920332210471463245177098542042929655603828371745720967733853731586590617864220983967545160313) (621452687180035114948355001747445783467929589754298835458510181750760202922045107531690701046457588126146866512071142661897800562798265652006198391603200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (207150895726678371649451667249148594489309863251432945152836727250253400974015035843896900348819196042048955504023714220632600187599421884002066130534400000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (3901350684289 : Int) * 207150895726678371649451667249148594489309863251432945152836727250253400974015035843896900348819196042048955504023714220632600187599421884002066130534400000000000000000000 ≤ (735024776799423741659482430821763973418547037597230641715185943388292897175061107944614891818461580330447231804616758302469672137978680589875658193516988249639159677890349 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (735024776799423741659482430821763973418547037597230641715185943388292897175061107944614891818461580330447231804616758302469672137978680589875658193516988249639159677890349 : Int) * 1099511627776 < ((3901350684289 : Int)+1) * 207150895726678371649451667249148594489309863251432945152836727250253400974015035843896900348819196042048955504023714220632600187599421884002066130534400000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) + ((q11EdgeS005G005082F04LogK : Rat) * L2.lo))) = N3.frac (3901350684289) 1099511627776 := root129_rdn_cert (3901350684289 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (621452687180035114948355001747445783467929589754298835458510181750760202922045107531690701046457588126146866512071142661897800562798265652006198391603200000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((3901350684291 : Int)-1) * 621452687180035114948355001747445783467929589754298835458510181750760202922045107531690701046457588126146866512071142661897800562798265652006198391603200000000000000000000 < (2205074330398791666003786608920738489182351023766418170879154771564083192246143920332210471463245177098542042929655603828371745720967733853731586590617864220983967545160313 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (2205074330398791666003786608920738489182351023766418170879154771564083192246143920332210471463245177098542042929655603828371745720967733853731586590617864220983967545160313 : Int) * 1099511627776 ≤ (3901350684291 : Int) * 621452687180035114948355001747445783467929589754298835458510181750760202922045107531690701046457588126146866512071142661897800562798265652006198391603200000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) + ((q11EdgeS005G005082F04LogUp - q11EdgeS005G005082F04LogDown) / q11EdgeS005G005082F04LogDown)) + ((q11EdgeS005G005082F04LogK : Rat) * L2.hi))) = N3.frac (3901350684291) 1099511627776 := root129_rup_cert (3901350684291 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G005082F04LogPositive.lo = N3.frac (3901350684289) (1099511627776) := by simp only [q11EdgeS005G005082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G005082F04LogPositive.hi = N3.frac (3901350684291) (1099511627776) := by simp only [q11EdgeS005G005082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (3901350684289 : Int) * 1099511627776 = (3901350684289 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) + ((q11EdgeS005G005082F04LogK : Rat) * L2.lo))) = q11EdgeS005G005082F04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (3901350684291 : Int) * 1099511627776 = (3901350684291 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082F04LogY * q11EdgeS005G005082F04LogP6) / ((1 : Rat) - (q11EdgeS005G005082F04LogY ^ 2))))) + ((q11EdgeS005G005082F04LogUp - q11EdgeS005G005082F04LogDown) / q11EdgeS005G005082F04LogDown)) + ((q11EdgeS005G005082F04LogK : Rat) * L2.hi))) = q11EdgeS005G005082F04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G005082F04LogValue : QI := ⟨((3901350684289 : Rat) / 1099511627776), ((3901350684291 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082F04LogValue_exact : logI q11EdgeS005G005082F04LogArgument = q11EdgeS005G005082F04LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082F04LogArgument q11EdgeS005G005082F04LogK q11EdgeS005G005082F04LogPositive q11EdgeS005G005082F04LogValue q11EdgeS005G005082F04LogK_exact q11EdgeS005G005082F04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F04LogArgument = N3.frac (4413724060678005089330623785611576134336201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082F04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (4413724060678005089330623785611576134336201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082F04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F04LogPositive.lo = N3.frac (3901350684289) (1099511627776) := by simp only [q11EdgeS005G005082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082F04LogPositive.hi = N3.frac (3901350684291) (1099511627776) := by simp only [q11EdgeS005G005082F04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082F04LogValue.lo = N3.frac (3901350684289) (1099511627776) := by simp only [q11EdgeS005G005082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082F04LogValue.hi = N3.frac (3901350684291) (1099511627776) := by simp only [q11EdgeS005G005082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3901350684289 : Int) * 1099511627776 = (3901350684289 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082F04LogPositive.lo = q11EdgeS005G005082F04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3901350684291 : Int) * 1099511627776 = (3901350684291 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082F04LogPositive.hi = q11EdgeS005G005082F04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082F04AtanMagnitude : Rat := ((2061483445569546363101 : Rat) / 404981560470000000000)
def q11EdgeS005G005082F04AtanReduced : Rat := ((404981560470000000000 : Rat) / 2061483445569546363101)
def q11EdgeS005G005082F04AtanRatio : Rat := ((-441557203689546363101 : Rat) / 8650915342748185452404)
def q11EdgeS005G005082F04AtanDown : Rat := ((-56120914441 : Rat) / 1099511627776)
def q11EdgeS005G005082F04AtanUp : Rat := ((-7015114305 : Rat) / 137438953472)
def q11EdgeS005G005082F04AtanIndex : Nat := 1
theorem q11EdgeS005G005082F04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082F04AtanArgument = q11EdgeS005G005082F04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082F04AtanArgument = N3.frac (2061483445569546363101) (404981560470000000000) := by simp only [q11EdgeS005G005082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 404981560470000000000 ≤ (2061483445569546363101 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082F04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082F04AtanMagnitude = N3.frac (2061483445569546363101) (404981560470000000000) := by simp only [q11EdgeS005G005082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2061483445569546363101 : Int) * 404981560470000000000 = (2061483445569546363101 : Int) * 404981560470000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F04AtanArgument = q11EdgeS005G005082F04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082F04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082F04AtanMagnitude = q11EdgeS005G005082F04AtanReduced := by
  have hBridge1 : q11EdgeS005G005082F04AtanMagnitude = N3.frac (2061483445569546363101) (404981560470000000000) := by simp only [q11EdgeS005G005082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 404981560470000000000 < (2061483445569546363101 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (404981560470000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 404981560470000000000 * (2061483445569546363101 : Int) = (404981560470000000000 : Int) * 1 * (2061483445569546363101 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G005082F04AtanMagnitude) = N3.frac (404981560470000000000) (2061483445569546363101) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G005082F04AtanReduced = N3.frac (404981560470000000000) (2061483445569546363101) := by simp only [q11EdgeS005G005082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (404981560470000000000 : Int) * 2061483445569546363101 = (404981560470000000000 : Int) * 2061483445569546363101 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G005082F04AtanMagnitude) = q11EdgeS005G005082F04AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G005082F04AtanIndex_exact : atIdx q11EdgeS005G005082F04AtanReduced = q11EdgeS005G005082F04AtanIndex := by
  have hBridge1 : q11EdgeS005G005082F04AtanReduced = N3.frac (404981560470000000000) (2061483445569546363101) := by simp only [q11EdgeS005G005082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (2061483445569546363101 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 2061483445569546363101 ≤ (404981560470000000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082F04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (2061483445569546363101 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (404981560470000000000 : Int) * 8 < (3 : Int) * 2061483445569546363101 := by decide +kernel
  have hBridge25 : q11EdgeS005G005082F04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G005082F04AtanIndex]
theorem q11EdgeS005G005082F04AtanRatio_exact : (q11EdgeS005G005082F04AtanReduced - (q11EdgeS005G005082F04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082F04AtanReduced * ((q11EdgeS005G005082F04AtanIndex : Rat) / 4)) = q11EdgeS005G005082F04AtanRatio := by
  have hBridge1 : q11EdgeS005G005082F04AtanReduced = N3.frac (404981560470000000000) (2061483445569546363101) := by simp only [q11EdgeS005G005082F04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G005082F04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082F04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G005082F04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8245933782278185452404 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((404981560470000000000 : Int) * 4 - (1 : Int) * 2061483445569546363101) * (8245933782278185452404 : Int) = (-441557203689546363101 : Int) * 2061483445569546363101 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082F04AtanReduced - ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-441557203689546363101) (8245933782278185452404) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (404981560470000000000 : Int) * (1 : Int) * (2061483445569546363101 : Int) = (101245390117500000000 : Int) * 2061483445569546363101 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082F04AtanReduced * ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat))) = N3.frac (101245390117500000000) (2061483445569546363101) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 2061483445569546363101 + (101245390117500000000 : Int) * 1) * (2061483445569546363101 : Int) = (2162728835687046363101 : Int) * 1 * 2061483445569546363101 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082F04AtanReduced * ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2162728835687046363101) (2061483445569546363101) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (8245933782278185452404 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2061483445569546363101 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8650915342748185452404 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2162728835687046363101 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-441557203689546363101 : Int) * 2061483445569546363101 * (8650915342748185452404 : Int) = (-441557203689546363101 : Int) * 8245933782278185452404 * (2162728835687046363101 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082F04AtanReduced - ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F04AtanReduced * ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-441557203689546363101) (8650915342748185452404) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082F04AtanRatio = N3.frac (-441557203689546363101) (8650915342748185452404) := by simp only [q11EdgeS005G005082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (8650915342748185452404 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (8650915342748185452404 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-441557203689546363101 : Int) * 8650915342748185452404 = (-441557203689546363101 : Int) * 8650915342748185452404 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082F04AtanReduced - ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082F04AtanReduced * ((q11EdgeS005G005082F04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082F04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082F04AtanDown_exact : rdn q11EdgeS005G005082F04AtanRatio = q11EdgeS005G005082F04AtanDown := by
  have hBridge1 : q11EdgeS005G005082F04AtanRatio = N3.frac (-441557203689546363101) (8650915342748185452404) := by simp only [q11EdgeS005G005082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8650915342748185452404 : Nat) := by decide +kernel
  have hInt3 : (-56120914441 : Int) * 8650915342748185452404 ≤ (-441557203689546363101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-441557203689546363101 : Int) * 1099511627776 < ((-56120914441 : Int)+1) * 8650915342748185452404 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082F04AtanRatio) = N3.frac (-56120914441) 1099511627776 := root129_rdn_cert (-56120914441 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56120914441 : Int) * 1099511627776 = (-56120914441 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082F04AtanRatio) = q11EdgeS005G005082F04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082F04AtanUp_exact : rup q11EdgeS005G005082F04AtanRatio = q11EdgeS005G005082F04AtanUp := by
  have hBridge1 : q11EdgeS005G005082F04AtanRatio = N3.frac (-441557203689546363101) (8650915342748185452404) := by simp only [q11EdgeS005G005082F04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (8650915342748185452404 : Nat) := by decide +kernel
  have hInt3 : ((-56120914440 : Int)-1) * 8650915342748185452404 < (-441557203689546363101 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-441557203689546363101 : Int) * 1099511627776 ≤ (-56120914440 : Int) * 8650915342748185452404 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082F04AtanRatio) = N3.frac (-56120914440) 1099511627776 := root129_rup_cert (-56120914440 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082F04AtanUp = N3.frac (-7015114305) (137438953472) := by simp only [q11EdgeS005G005082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-56120914440 : Int) * 137438953472 = (-7015114305 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082F04AtanRatio) = q11EdgeS005G005082F04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082F04AtanH0 : Rat := ((8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G005082F04AtanH1 : Rat := ((2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G005082F04AtanH2 : Rat := ((1222151097074378178504955024730152110899540753905120468431618548313963813493 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G005082F04AtanH3 : Rat := ((144396103314072279639367408835349145463983032157855 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G005082F04AtanH4 : Rat := ((13269838002421674540685607 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082F04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082F04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082F04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082F04AtanP1 : Rat := ((3149557037694042342481 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082F04AtanP2 : Rat := ((9919709533688071256955689950750513697235361 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082F04AtanP3 : Rat := ((31242690973707951831794205639920836964732956733228662962025670641 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082F04AtanP4 : Rat := ((98400637232742012103486742380752925560657683999362222437900457394381791117534628800321 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082F04AtanP5 : Rat := ((309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082F04AtanP6 : Rat := ((976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082F04AtanH6_exact : hsum (-q11EdgeS005G005082F04AtanDown ^ 2) 6 0 = q11EdgeS005G005082F04AtanH6 := by
  have hBridge1 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge8 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (-3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082F04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082F04AtanH5_exact : hsum (-q11EdgeS005G005082F04AtanDown ^ 2) 5 1 = q11EdgeS005G005082F04AtanH5 := by
  have hBridge1 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge8 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (-3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082F04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3149557037694042342481 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH6)) = q11EdgeS005G005082F04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F04AtanDown ^ 2) 5 0 q11EdgeS005G005082F04AtanH6 q11EdgeS005G005082F04AtanH5 q11EdgeS005G005082F04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_a591ea7f0cd63868 : q11EdgeS005G005082F04AtanH4 = N3.frac (13269838002421674540685607) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanH4_exact : hsum (-q11EdgeS005G005082F04AtanDown ^ 2) 4 2 = q11EdgeS005G005082F04AtanH4 := by
  have hBridge1 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge8 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (-3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F04AtanH4 = N3.frac (13269838002421674540685607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a591ea7f0cd63868
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082F04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3149557037694042342481 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-3149557037694042342481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH5) = N3.frac (-3149557037694042342481) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-3149557037694042342481 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13269838002421674540685607 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH5)) = N3.frac (13269838002421674540685607) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13269838002421674540685607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13269838002421674540685607 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH5)) = q11EdgeS005G005082F04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F04AtanDown ^ 2) 4 1 q11EdgeS005G005082F04AtanH5 q11EdgeS005G005082F04AtanH4 q11EdgeS005G005082F04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_f9a46b9f06ab25e2 : q11EdgeS005G005082F04AtanH3 = N3.frac (144396103314072279639367408835349145463983032157855) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanH3_exact : hsum (-q11EdgeS005G005082F04AtanDown ^ 2) 3 3 = q11EdgeS005G005082F04AtanH3 := by
  have hBridge1 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge8 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (-3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F04AtanH3 = N3.frac (144396103314072279639367408835349145463983032157855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9a46b9f06ab25e2
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F04AtanH4 = N3.frac (13269838002421674540685607) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_a591ea7f0cd63868
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3149557037694042342481 : Int) * (13269838002421674540685607 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-41794111669587037542484229080410497422041370967 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH4) = N3.frac (-41794111669587037542484229080410497422041370967) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-41794111669587037542484229080410497422041370967 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144396103314072279639367408835349145463983032157855 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH4)) = N3.frac (144396103314072279639367408835349145463983032157855) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144396103314072279639367408835349145463983032157855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144396103314072279639367408835349145463983032157855 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH4)) = q11EdgeS005G005082F04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F04AtanDown ^ 2) 3 2 q11EdgeS005G005082F04AtanH4 q11EdgeS005G005082F04AtanH3 q11EdgeS005G005082F04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_51815d39b19ff889 : q11EdgeS005G005082F04AtanH2 = N3.frac (1222151097074378178504955024730152110899540753905120468431618548313963813493) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanH2_exact : hsum (-q11EdgeS005G005082F04AtanDown ^ 2) 2 4 = q11EdgeS005G005082F04AtanH2 := by
  have hBridge1 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge8 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (-3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F04AtanH2 = N3.frac (1222151097074378178504955024730152110899540753905120468431618548313963813493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51815d39b19ff889
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F04AtanH3 = N3.frac (144396103314072279639367408835349145463983032157855) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_f9a46b9f06ab25e2
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3149557037694042342481 : Int) * (144396103314072279639367408835349145463983032157855 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-454783763408432379254028656938084113781117325936693909330909836364338255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH3) = N3.frac (-454783763408432379254028656938084113781117325936693909330909836364338255) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-454783763408432379254028656938084113781117325936693909330909836364338255 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1222151097074378178504955024730152110899540753905120468431618548313963813493 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH3)) = N3.frac (1222151097074378178504955024730152110899540753905120468431618548313963813493) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1222151097074378178504955024730152110899540753905120468431618548313963813493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1222151097074378178504955024730152110899540753905120468431618548313963813493 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH3)) = q11EdgeS005G005082F04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F04AtanDown ^ 2) 2 3 q11EdgeS005G005082F04AtanH3 q11EdgeS005G005082F04AtanH2 q11EdgeS005G005082F04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_16ae3032425209a5 : q11EdgeS005G005082F04AtanH1 = N3.frac (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanH1_exact : hsum (-q11EdgeS005G005082F04AtanDown ^ 2) 1 5 = q11EdgeS005G005082F04AtanH1 := by
  have hBridge1 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge8 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (-3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F04AtanH1 = N3.frac (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16ae3032425209a5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F04AtanH2 = N3.frac (1222151097074378178504955024730152110899540753905120468431618548313963813493) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_51815d39b19ff889
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3149557037694042342481 : Int) * (1222151097074378178504955024730152110899540753905120468431618548313963813493 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-3849234588916102514788748694403408554793319037490321558588975110472749763588305818399949514896133 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH2) = N3.frac (-3849234588916102514788748694403408554793319037490321558588975110472749763588305818399949514896133) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-3849234588916102514788748694403408554793319037490321558588975110472749763588305818399949514896133 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH2)) = N3.frac (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH2)) = q11EdgeS005G005082F04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F04AtanDown ^ 2) 1 4 q11EdgeS005G005082F04AtanH2 q11EdgeS005G005082F04AtanH1 q11EdgeS005G005082F04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_55ea6ceba41b624d : q11EdgeS005G005082F04AtanH0 = N3.frac (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanH0_exact : hsum (-q11EdgeS005G005082F04AtanDown ^ 2) 0 6 = q11EdgeS005G005082F04AtanH0 := by
  have hBridge1 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge8 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (-3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082F04AtanH0 = N3.frac (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55ea6ceba41b624d
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082F04AtanH1 = N3.frac (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_16ae3032425209a5
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3149557037694042342481 : Int) * (2463215791899735042651461321931429283811330404284443627730244081924191033513051529458121260896849147 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-7758038632736914160264688678907518193406903894538940302786230599969632501921887090708773272248558418563495967895966713707 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH1) = N3.frac (-7758038632736914160264688678907518193406903894538940302786230599969632501921887090708773272248558418563495967895966713707) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-7758038632736914160264688678907518193406903894538940302786230599969632501921887090708773272248558418563495967895966713707 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH1)) = N3.frac (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082F04AtanDown ^ 2)) * q11EdgeS005G005082F04AtanH1)) = q11EdgeS005G005082F04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082F04AtanDown ^ 2) 0 5 q11EdgeS005G005082F04AtanH1 q11EdgeS005G005082F04AtanH0 q11EdgeS005G005082F04AtanH1_exact hBridge33
theorem q11EdgeS005G005082F04AtanP0_exact : (q11EdgeS005G005082F04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082F04AtanP0 := by
  have hBridge1 : q11EdgeS005G005082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082F04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_20931930a64dcfe6 : q11EdgeS005G005082F04AtanP1 = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanP1_exact : (q11EdgeS005G005082F04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082F04AtanP1 := by
  have hBridge1 : q11EdgeS005G005082F04AtanP1 = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20931930a64dcfe6
  have hBridge2 : q11EdgeS005G005082F04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082F04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge10 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3149557037694042342481 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F04AtanP0 * (q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3149557037694042342481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (3149557037694042342481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F04AtanP0 * (q11EdgeS005G005082F04AtanDown ^ 2)) = q11EdgeS005G005082F04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04AtanDown ^ 2) 0 q11EdgeS005G005082F04AtanP0 q11EdgeS005G005082F04AtanP1 q11EdgeS005G005082F04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_e8694543944c5673 : q11EdgeS005G005082F04AtanP2 = N3.frac (9919709533688071256955689950750513697235361) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanP2_exact : (q11EdgeS005G005082F04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082F04AtanP2 := by
  have hBridge1 : q11EdgeS005G005082F04AtanP2 = N3.frac (9919709533688071256955689950750513697235361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8694543944c5673
  have hBridge2 : q11EdgeS005G005082F04AtanP1 = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_20931930a64dcfe6
  have hBridge3 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge10 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3149557037694042342481 : Int) * (3149557037694042342481 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (9919709533688071256955689950750513697235361 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F04AtanP1 * (q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (9919709533688071256955689950750513697235361) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (9919709533688071256955689950750513697235361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (9919709533688071256955689950750513697235361 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F04AtanP1 * (q11EdgeS005G005082F04AtanDown ^ 2)) = q11EdgeS005G005082F04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04AtanDown ^ 2) 1 q11EdgeS005G005082F04AtanP1 q11EdgeS005G005082F04AtanP2 q11EdgeS005G005082F04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a1f1a67b77ed1f4c : q11EdgeS005G005082F04AtanP3 = N3.frac (31242690973707951831794205639920836964732956733228662962025670641) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanP3_exact : (q11EdgeS005G005082F04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082F04AtanP3 := by
  have hBridge1 : q11EdgeS005G005082F04AtanP3 = N3.frac (31242690973707951831794205639920836964732956733228662962025670641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1f1a67b77ed1f4c
  have hBridge2 : q11EdgeS005G005082F04AtanP2 = N3.frac (9919709533688071256955689950750513697235361) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_e8694543944c5673
  have hBridge3 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge10 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (9919709533688071256955689950750513697235361 : Int) * (3149557037694042342481 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (31242690973707951831794205639920836964732956733228662962025670641 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F04AtanP2 * (q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (31242690973707951831794205639920836964732956733228662962025670641) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31242690973707951831794205639920836964732956733228662962025670641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (31242690973707951831794205639920836964732956733228662962025670641 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F04AtanP2 * (q11EdgeS005G005082F04AtanDown ^ 2)) = q11EdgeS005G005082F04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04AtanDown ^ 2) 2 q11EdgeS005G005082F04AtanP2 q11EdgeS005G005082F04AtanP3 q11EdgeS005G005082F04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_c6c21fb08ef010e4 : q11EdgeS005G005082F04AtanP4 = N3.frac (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanP4_exact : (q11EdgeS005G005082F04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082F04AtanP4 := by
  have hBridge1 : q11EdgeS005G005082F04AtanP4 = N3.frac (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6c21fb08ef010e4
  have hBridge2 : q11EdgeS005G005082F04AtanP3 = N3.frac (31242690973707951831794205639920836964732956733228662962025670641) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_a1f1a67b77ed1f4c
  have hBridge3 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge10 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31242690973707951831794205639920836964732956733228662962025670641 : Int) * (3149557037694042342481 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F04AtanP3 * (q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F04AtanP3 * (q11EdgeS005G005082F04AtanDown ^ 2)) = q11EdgeS005G005082F04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04AtanDown ^ 2) 3 q11EdgeS005G005082F04AtanP3 q11EdgeS005G005082F04AtanP4 q11EdgeS005G005082F04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_53fdb6a96ac4091b : q11EdgeS005G005082F04AtanP5 = N3.frac (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanP5_exact : (q11EdgeS005G005082F04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082F04AtanP5 := by
  have hBridge1 : q11EdgeS005G005082F04AtanP5 = N3.frac (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53fdb6a96ac4091b
  have hBridge2 : q11EdgeS005G005082F04AtanP4 = N3.frac (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6c21fb08ef010e4
  have hBridge3 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge10 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (98400637232742012103486742380752925560657683999362222437900457394381791117534628800321 : Int) * (3149557037694042342481 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F04AtanP4 * (q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F04AtanP4 * (q11EdgeS005G005082F04AtanDown ^ 2)) = q11EdgeS005G005082F04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04AtanDown ^ 2) 4 q11EdgeS005G005082F04AtanP4 q11EdgeS005G005082F04AtanP5 q11EdgeS005G005082F04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_0b50df0584055665 : q11EdgeS005G005082F04AtanP6 = N3.frac (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanP6_exact : (q11EdgeS005G005082F04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082F04AtanP6 := by
  have hBridge1 : q11EdgeS005G005082F04AtanP6 = N3.frac (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b50df0584055665
  have hBridge2 : q11EdgeS005G005082F04AtanP5 = N3.frac (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_53fdb6a96ac4091b
  have hBridge3 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-56120914441 : Int) * (-56120914441 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (3149557037694042342481 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082F04AtanDown ^ 2) = (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanDown) := pow_two q11EdgeS005G005082F04AtanDown
  have hBridge10 : (q11EdgeS005G005082F04AtanDown ^ 2) = N3.frac (3149557037694042342481) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (309918419509961019792711213372551702927572118252926270449138310462812466484393360185300045975086593644736401 : Int) * (3149557037694042342481 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082F04AtanP5 * (q11EdgeS005G005082F04AtanDown ^ 2)) = N3.frac (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082F04AtanP5 * (q11EdgeS005G005082F04AtanDown ^ 2)) = q11EdgeS005G005082F04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082F04AtanDown ^ 2) 5 q11EdgeS005G005082F04AtanP5 q11EdgeS005G005082F04AtanP6 q11EdgeS005G005082F04AtanP5_exact hBridge19
def q11EdgeS005G005082F04AtanSeries : QI := ⟨((-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329 : Rat) / (45045 * 2 ^ 520)), ((-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G005082F04AtanShifted : QI := ⟨((2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399 : Rat) / (4295825958251953125 * 2 ^ 520)), ((2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G005082F04AtanPositive : QI := ⟨((20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127 : Rat) / (4295825958251953125 * 2 ^ 520)), ((20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G005082F04AtanValue : QI := ⟨((756912095805 : Rat) / 549755813888), ((378456047903 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_bf9ba81c35553e74 : q11EdgeS005G005082F04AtanSeries.lo = N3.frac (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_acfb27c3ae7521da : q11EdgeS005G005082F04AtanSeries.hi = N3.frac (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanSeries_exact : atser q11EdgeS005G005082F04AtanRatio = q11EdgeS005G005082F04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082F04AtanRatio q11EdgeS005G005082F04AtanDown q11EdgeS005G005082F04AtanUp q11EdgeS005G005082F04AtanH0 q11EdgeS005G005082F04AtanP6 q11EdgeS005G005082F04AtanSeries
    q11EdgeS005G005082F04AtanDown_exact q11EdgeS005G005082F04AtanUp_exact q11EdgeS005G005082F04AtanH0_exact q11EdgeS005G005082F04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F04AtanDown = N3.frac (-56120914441) (1099511627776) := by simp only [q11EdgeS005G005082F04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082F04AtanUp = N3.frac (-7015114305) (137438953472) := by simp only [q11EdgeS005G005082F04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082F04AtanH0 = N3.frac (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_55ea6ceba41b624d
  have hBridge7 : q11EdgeS005G005082F04AtanP6 = N3.frac (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_0b50df0584055665
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-56120914441 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082F04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-56120914441 : Int) * (8939737788938401348997495242311528626359023668258720531655448439813374377786432852301012375843429027506840994917674097834133 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-501706259577986538326407411617069861107817024634641622409165453982253321463254009074576705522391215664767259017966103883271241502414653 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanH0) = N3.frac (-501706259577986538326407411617069861107817024634641622409165453982253321463254009074576705522391215664767259017966103883271241502414653) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G005082F04AtanDown) = N3.frac (56120914441) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-56120914441) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (56120914441 : Int) * (976105739278612327338532481676261614180909862416637859369572802279944611588816753725925054288505911828525104999615656265809350881 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (54779946679424055483773666646652878310179394684217214800561185435473381277194962108280007935303520407451347280903971583177552134410348972521 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G005082F04AtanDown) * q11EdgeS005G005082F04AtanP6) = N3.frac (54779946679424055483773666646652878310179394684217214800561185435473381277194962108280007935303520407451347280903971583177552134410348972521) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (54779946679424055483773666646652878310179394684217214800561185435473381277194962108280007935303520407451347280903971583177552134410348972521 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (54779946679424055483773666646652878310179394684217214800561185435473381277194962108280007935303520407451347280903971583177552134410348972521 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G005082F04AtanDown) * q11EdgeS005G005082F04AtanP6) / (13 : Rat)) = N3.frac (54779946679424055483773666646652878310179394684217214800561185435473381277194962108280007935303520407451347280903971583177552134410348972521) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-501706259577986538326407411617069861107817024634641622409165453982253321463254009074576705522391215664767259017966103883271241502414653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (54779946679424055483773666646652878310179394684217214800561185435473381277194962108280007935303520407451347280903971583177552134410348972521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanH0) - (((-q11EdgeS005G005082F04AtanDown) * q11EdgeS005G005082F04AtanP6) / (13 : Rat))) = N3.frac (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-501706259577986538326407411617069861107817024634641622409165453982253321463254009074576705522391215664767259017966103883271241502414653 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (54779946679424055483773666646652878310179394684217214800561185435473381277194962108280007935303520407451347280903971583177552134410348972521 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7884833463859394378512860222794023168809303872267428521496771669118235181195351185710586918280474221229438351700473995782887769512210537872853007703386106174799 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanH0) + (((-q11EdgeS005G005082F04AtanDown) * q11EdgeS005G005082F04AtanP6) / (13 : Rat))) = N3.frac (-7884833463859394378512860222794023168809303872267428521496771669118235181195351185710586918280474221229438351700473995782887769512210537872853007703386106174799) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-7015114305 : Int) * 1099511627776 - (-56120914441 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G005082F04AtanUp - q11EdgeS005G005082F04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-7884833463859394378512860222794023168809303872267428521496771669118235181195351185710586918280474221229438351700473995782887769512210537872853007703386106174799 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanH0) + (((-q11EdgeS005G005082F04AtanDown) * q11EdgeS005G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F04AtanUp - q11EdgeS005G005082F04AtanDown)) = N3.frac (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G005082F04AtanSeries.lo = N3.frac (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9ba81c35553e74
  have hBridge53 : q11EdgeS005G005082F04AtanSeries.hi = N3.frac (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acfb27c3ae7521da
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanH0) - (((-q11EdgeS005G005082F04AtanDown) * q11EdgeS005G005082F04AtanP6) / (13 : Rat))) = q11EdgeS005G005082F04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G005082F04AtanDown * q11EdgeS005G005082F04AtanH0) + (((-q11EdgeS005G005082F04AtanDown) * q11EdgeS005G005082F04AtanP6) / (13 : Rat))) + (q11EdgeS005G005082F04AtanUp - q11EdgeS005G005082F04AtanDown)) = q11EdgeS005G005082F04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_0a1d0f10c34da2a6 : q11EdgeS005G005082F04AtanShifted.lo = N3.frac (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_8c591a2883d9ca4b : q11EdgeS005G005082F04AtanShifted.hi = N3.frac (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanShifted_exact : atanS q11EdgeS005G005082F04AtanReduced = q11EdgeS005G005082F04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082F04AtanReduced q11EdgeS005G005082F04AtanRatio q11EdgeS005G005082F04AtanIndex q11EdgeS005G005082F04AtanSeries q11EdgeS005G005082F04AtanShifted
    q11EdgeS005G005082F04AtanIndex_exact q11EdgeS005G005082F04AtanRatio_exact q11EdgeS005G005082F04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082F04AtanSeries.lo = N3.frac (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bf9ba81c35553e74
  have hBridge9 : q11EdgeS005G005082F04AtanSeries.hi = N3.frac (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_acfb27c3ae7521da
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7884833463859394758137890711202727671360813733571875211039976830743533749084366253541119169241561631609893343353870419420724426176733609293289299167104485745329 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G005082F04AtanSeries.lo) = N3.frac (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-7884833463718775215063876352731439121593270696024982918160428043627784455949026315735450575922155032816943355859579591670524008183885083808379466891764265196879 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G005082F04AtanSeries.hi) = N3.frac (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082F04AtanShifted.lo = N3.frac (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a1d0f10c34da2a6
  have hBridge21 : q11EdgeS005G005082F04AtanShifted.hi = N3.frac (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c591a2883d9ca4b
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G005082F04AtanSeries.lo) = q11EdgeS005G005082F04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G005082F04AtanSeries.hi) = q11EdgeS005G005082F04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082F04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_1dd3d1733e554b31 : q11EdgeS005G005082F04AtanPositive.lo = N3.frac (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b50699290b3077f3 : q11EdgeS005G005082F04AtanPositive.hi = N3.frac (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082F04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082F04AtanPositive_exact : atanP q11EdgeS005G005082F04AtanMagnitude = q11EdgeS005G005082F04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082F04AtanMagnitude q11EdgeS005G005082F04AtanReduced q11EdgeS005G005082F04AtanShifted q11EdgeS005G005082F04AtanPositive
    q11EdgeS005G005082F04AtanReduced_exact q11EdgeS005G005082F04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F04AtanMagnitude = N3.frac (2061483445569546363101) (404981560470000000000) := by simp only [q11EdgeS005G005082F04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 404981560470000000000 < (2061483445569546363101 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G005082F04AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G005082F04AtanShifted.lo = N3.frac (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0a1d0f10c34da2a6
  have hBridge24 : q11EdgeS005G005082F04AtanShifted.hi = N3.frac (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_8c591a2883d9ca4b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2860251130063587238785260564686265478181474015971672772813298133099151352299592838220768336873426139996399451458196110315102742580917179468348883261983962868055166130877848033 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F04AtanShifted.hi) = N3.frac (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (2860251130050176714094323601693418811427809736125337013616878369513993530138727670190536728862604414564879877625885810615400219317035707764324378388251638575968813105024378399 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F04AtanShifted.lo) = N3.frac (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G005082F04AtanPositive.lo = N3.frac (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dd3d1733e554b31
  have hBridge46 : q11EdgeS005G005082F04AtanPositive.hi = N3.frac (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b50699290b3077f3
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G005082F04AtanShifted.hi) = q11EdgeS005G005082F04AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G005082F04AtanShifted.lo) = q11EdgeS005G005082F04AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G005082F04AtanValue_exact : atanI q11EdgeS005G005082F04AtanArgument = q11EdgeS005G005082F04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082F04AtanArgument q11EdgeS005G005082F04AtanMagnitude q11EdgeS005G005082F04AtanPositive q11EdgeS005G005082F04AtanValue
    q11EdgeS005G005082F04AtanMagnitude_exact q11EdgeS005G005082F04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F04AtanArgument = N3.frac (2061483445569546363101) (404981560470000000000) := by simp only [q11EdgeS005G005082F04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (404981560470000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 404981560470000000000 ≤ (2061483445569546363101 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082F04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082F04AtanPositive.lo = N3.frac (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1dd3d1733e554b31
  have hBridge10 : q11EdgeS005G005082F04AtanPositive.hi = N3.frac (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_b50699290b3077f3
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1513824191610 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1458903716761049871703748596237452470974198644679844251454967982395420200472752863645019509516654145041650777750563204986626749621259520136668141841315856072957197164899991552 rfl
  have hInt13 : (20301121848396909691187708063179132978747958797960253785074484193573465801885108814387837610826461211490277374539656984095126472878814915938754888716630981275429753601268164127 : Int) * 1099511627776 < ((1513824191610 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13286084276507121181770664393122467910185665451721141092772517985193614485432103668826670621365381130844518290902031134874392382489681232872050210685028335927042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G005082F04AtanPositive.lo) = N3.frac (1513824191610) 1099511627776 := root129_rdn_cert (1513824191610 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1513824191612 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1458943636816647063179359238655048867771777424485317555685382547967786047267696761976754578598116592944699258775569169765212447058753148825719308011299981213317128443444330495 rfl
  have hInt17 : (20301121848410320215952369966138320500768995142753389146176703277640628550767111412256014392266807219584155399026377460174259841485959359342084489250918009332559698389753354721 : Int) * 1099511627776 ≤ (1513824191612 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13286044356451523990295053750704871513388086671915667788542103419621248638637159770494935552283918682941469809877025170095806685052187604182999044515044210786682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G005082F04AtanPositive.hi) = N3.frac (1513824191612) 1099511627776 := root129_rup_cert (1513824191612 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082F04AtanValue.lo = N3.frac (756912095805) (549755813888) := by simp only [q11EdgeS005G005082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082F04AtanValue.hi = N3.frac (378456047903) (274877906944) := by simp only [q11EdgeS005G005082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1513824191610 : Int) * 549755813888 = (756912095805 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082F04AtanPositive.lo) = q11EdgeS005G005082F04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1513824191612 : Int) * 274877906944 = (378456047903 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082F04AtanPositive.hi) = q11EdgeS005G005082F04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082F04 : EV := ⟨⟨((207622368385 : Rat) / 34359738368), ((6643915788329 : Rat) / 1099511627776)⟩, ⟨((3901350684289 : Rat) / 2199023255552), ((3901350684291 : Rat) / 2199023255552)⟩, ⟨((756912095805 : Rat) / 549755813888), ((378456047903 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G005082F04AtU_exact : edge q11EdgeS005G005082F04U q11EdgeS005G005082Y = q11EdgeS005G005082F04 := by
  refine q11Edge082_exact q11EdgeS005G005082F04U q11EdgeS005G005082Y q11EdgeS005G005082F04LogArgument q11EdgeS005G005082F04AtanArgument q11EdgeS005G005082F04LogValue q11EdgeS005G005082F04AtanValue q11EdgeS005G005082F04
    q11EdgeS005G005082F04LogArgument_exact q11EdgeS005G005082F04AtanArgument_exact q11EdgeS005G005082F04LogValue_exact q11EdgeS005G005082F04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082F04U = N3.frac (2061483445569546363101) (356375797868763245000) := by simp only [q11EdgeS005G005082F04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (2061483445569546363101 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082F04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082F04LogValue.lo = N3.frac (3901350684289) (1099511627776) := by simp only [q11EdgeS005G005082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082F04LogValue.hi = N3.frac (3901350684291) (1099511627776) := by simp only [q11EdgeS005G005082F04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (3901350684289 : Int) * (2199023255552 : Int) = (3901350684289 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.lo) = N3.frac (3901350684289) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (3901350684291 : Int) * (2199023255552 : Int) = (3901350684291 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.hi) = N3.frac (3901350684291) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082F04AtanValue.lo = N3.frac (756912095805) (549755813888) := by simp only [q11EdgeS005G005082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082F04AtanValue.hi = N3.frac (378456047903) (274877906944) := by simp only [q11EdgeS005G005082F04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((3901350684289 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702327428737 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.lo) - (1 : Rat)) = N3.frac (1702327428737) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2061483445569546363101 : Int) * (1702327428737 : Int) * (783678667229309254267819786240000 : Int) = (3509319813280297154809235103833437 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.lo) - (1 : Rat))) = N3.frac (3509319813280297154809235103833437) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (756912095805 : Int) * (306124479386448927448367104 : Int) = (478961627652698501294296875 : Int) * 71275159573752649 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.lo) = N3.frac (478961627652698501294296875) (306124479386448927448367104) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (306124479386448927448367104 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3509319813280297154809235103833437 : Int) * 306124479386448927448367104 + (478961627652698501294296875 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (4735461580071205318122635103833437 : Int) * 783678667229309254267819786240000 * 306124479386448927448367104 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.lo)) = N3.frac (4735461580071205318122635103833437) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((3901350684291 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (1702327428739 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.hi) - (1 : Rat)) = N3.frac (1702327428739) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (2061483445569546363101 : Int) * (1702327428739 : Int) * (783678667229309254267819786240000 : Int) = (3509319813284420121700374196559639 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.hi) - (1 : Rat))) = N3.frac (3509319813284420121700374196559639) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (378456047903 : Int) * (153062239693224463724183552 : Int) = (239480813826665642491265625 : Int) * 71275159573752649 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.hi) = N3.frac (239480813826665642491265625) (153062239693224463724183552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (153062239693224463724183552 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((3509319813284420121700374196559639 : Int) * 153062239693224463724183552 + (239480813826665642491265625 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (4735461580076948211255654196559639 : Int) * 783678667229309254267819786240000 * 153062239693224463724183552 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.hi)) = N3.frac (4735461580076948211255654196559639) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt79 : (6643915788320 : Int) * 783678667229309254267819786240000 ≤ (4735461580071205318122635103833437 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (4735461580071205318122635103833437 : Int) * 1099511627776 < ((6643915788320 : Int)+1) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.lo))) = N3.frac (6643915788320) 1099511627776 := root129_rdn_cert (6643915788320 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt83 : ((6643915788329 : Int)-1) * 783678667229309254267819786240000 < (4735461580076948211255654196559639 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (4735461580076948211255654196559639 : Int) * 1099511627776 ≤ (6643915788329 : Int) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.hi))) = N3.frac (6643915788329) 1099511627776 := root129_rup_cert (6643915788329 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082F04.g.lo = N3.frac (207622368385) (34359738368) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (6643915788320 : Int) * 34359738368 = (207622368385 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.lo))) = q11EdgeS005G005082F04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082F04.g.hi = N3.frac (6643915788329) (1099511627776) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (6643915788329 : Int) * 1099511627776 = (6643915788329 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082F04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082F04AtanValue.hi))) = q11EdgeS005G005082F04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082F04.l.lo = N3.frac (3901350684289) (2199023255552) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (3901350684289 : Int) * 2199023255552 = (3901350684289 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.lo) = q11EdgeS005G005082F04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082F04.l.hi = N3.frac (3901350684291) (2199023255552) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (3901350684291 : Int) * 2199023255552 = (3901350684291 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082F04LogValue.hi) = q11EdgeS005G005082F04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082F04.a.lo = N3.frac (756912095805) (549755813888) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (756912095805 : Int) * 549755813888 = (756912095805 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082F04AtanValue.lo = q11EdgeS005G005082F04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082F04.a.hi = N3.frac (378456047903) (274877906944) := by simp only [q11EdgeS005G005082F04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (378456047903 : Int) * 274877906944 = (378456047903 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082F04AtanValue.hi = q11EdgeS005G005082F04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082F04_exact : edge (q11EdgeS005G005082X + frequencyEdge 4) q11EdgeS005G005082Y = q11EdgeS005G005082F04 := by
  rw [q11EdgeS005G005082F04U_exact]
  exact q11EdgeS005G005082F04AtU_exact

end Li2Lean.P0.Q11Data
end
