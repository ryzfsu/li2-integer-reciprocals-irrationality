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

def q11EdgeS005G005082P00U : Rat := ((368698405692920949351 : Rat) / 356375797868763245000)
def q11EdgeS005G005082P00LogArgument : Rat := ((299948578681217989734638412359491107321201 : Rat) / 127003709306597597437112105862930025000000)
def q11EdgeS005G005082P00AtanArgument : Rat := ((122899468564306983117 : Rat) / 134993853490000000000)
theorem q11EdgeS005G005082P00U_exact : q11EdgeS005G005082X - pinnedEdge 0 = q11EdgeS005G005082P00U := by
  have hBridge1 : q11EdgeS005G005082X = N3.frac (457792355160111760601) (356375797868763245000) := by simp only [q11EdgeS005G005082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((457792355160111760601 : Int) * 32 - (8 : Int) * 356375797868763245000) * (356375797868763245000 : Int) = (368698405692920949351 : Int) * 356375797868763245000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082X - pinnedEdge 0) = N3.frac (368698405692920949351) (356375797868763245000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G005082P00U = N3.frac (368698405692920949351) (356375797868763245000) := by simp only [q11EdgeS005G005082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (368698405692920949351 : Int) * 356375797868763245000 = (368698405692920949351 : Int) * 356375797868763245000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G005082X - pinnedEdge 0) = q11EdgeS005G005082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G005082P00LogArgument_exact : q11EdgeS005G005082P00U ^ 2 + q11EdgeS005G005082Y ^ 2 = q11EdgeS005G005082P00LogArgument := by
  have hBridge1 : q11EdgeS005G005082P00U = N3.frac (368698405692920949351) (356375797868763245000) := by simp only [q11EdgeS005G005082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (368698405692920949351 : Int) * (368698405692920949351 : Int) * (127003709306597597437112105862930025000000 : Int) = (135938514360501723113738412359491107321201 : Int) * 356375797868763245000 * 356375797868763245000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00U * q11EdgeS005G005082P00U) = N3.frac (135938514360501723113738412359491107321201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00U ^ 2) = (q11EdgeS005G005082P00U * q11EdgeS005G005082P00U) := pow_two q11EdgeS005G005082P00U
  have hBridge8 : (q11EdgeS005G005082P00U ^ 2) = N3.frac (135938514360501723113738412359491107321201) (127003709306597597437112105862930025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((135938514360501723113738412359491107321201 : Int) * 5080148372263903897484484234517201 + (6560402572828650664836000000000000 : Int) * 127003709306597597437112105862930025000000) * (127003709306597597437112105862930025000000 : Int) = (299948578681217989734638412359491107321201 : Int) * 127003709306597597437112105862930025000000 * 5080148372263903897484484234517201 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G005082P00U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = N3.frac (299948578681217989734638412359491107321201) (127003709306597597437112105862930025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G005082P00LogArgument = N3.frac (299948578681217989734638412359491107321201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (299948578681217989734638412359491107321201 : Int) * 127003709306597597437112105862930025000000 = (299948578681217989734638412359491107321201 : Int) * 127003709306597597437112105862930025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G005082P00U ^ 2) + (q11EdgeS005G005082Y ^ 2)) = q11EdgeS005G005082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G005082P00AtanArgument_exact : q11EdgeS005G005082P00U / q11EdgeS005G005082Y = q11EdgeS005G005082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G005082P00U = N3.frac (368698405692920949351) (356375797868763245000) := by simp only [q11EdgeS005G005082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082Y = N3.frac (80996312094000000) (71275159573752649) := by simp only [q11EdgeS005G005082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (80996312094000000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (368698405692920949351 : Int) * 71275159573752649 * (134993853490000000000 : Int) = (122899468564306983117 : Int) * 356375797868763245000 * (80996312094000000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P00U / q11EdgeS005G005082Y) = N3.frac (122899468564306983117) (134993853490000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G005082P00AtanArgument = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (122899468564306983117 : Int) * 134993853490000000000 = (122899468564306983117 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P00U / q11EdgeS005G005082Y) = q11EdgeS005G005082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G005082P00LogK : Int := 1
def q11EdgeS005G005082P00LogDown : Rat := ((1298375267129 : Rat) / 1099511627776)
def q11EdgeS005G005082P00LogUp : Rat := ((649187633565 : Rat) / 549755813888)
def q11EdgeS005G005082P00LogY : Rat := ((198863639353 : Rat) / 2397886894905)
theorem q11EdgeS005G005082P00LogK_exact : logRed q11EdgeS005G005082P00LogArgument = q11EdgeS005G005082P00LogK := by
  have hBridge1 : q11EdgeS005G005082P00LogArgument = N3.frac (299948578681217989734638412359491107321201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (127003709306597597437112105862930025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-50824822496940943404164936862803665881199 : Int) * 299948578681217989734638412359491107321201 + (120034551375821029547848559485596399555280 : Int) * 127003709306597597437112105862930025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G005082P00LogArgument.num = (299948578681217989734638412359491107321201 : Int) ∧ q11EdgeS005G005082P00LogArgument.den = (127003709306597597437112105862930025000000 : Nat) := N3.canonical hInt2 (-50824822496940943404164936862803665881199) (120034551375821029547848559485596399555280) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 137 ≤ 299948578681217989734638412359491107321201 := by decide +kernel
  have hInt6 : (299948578681217989734638412359491107321201 : Nat) < 2 ^ (137 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 299948578681217989734638412359491107321201 = 137 := N3.log2 hInt5 hInt6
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
  have hInt21 : (299948578681217989734638412359491107321201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (299948578681217989734638412359491107321201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P00LogArgument / pow2z (1 : Int)) = N3.frac (299948578681217989734638412359491107321201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt41 : (299948578681217989734638412359491107321201 : Int) * 3 ≤ (4 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G005082P00LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (254007418613195194874224211725860050000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 254007418613195194874224211725860050000000 ≤ (299948578681217989734638412359491107321201 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G005082P00LogArgument / pow2z (1 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (137 : Int) - 136 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G005082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G005082P00LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 299948578681217989734638412359491107321201 : Int) - (Nat.log2 127003709306597597437112105862930025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G005082P00LogArgument (1) he hBridge42 hBridge46
theorem q11EdgeS005G005082P00LogDown_exact : rdn (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK) = q11EdgeS005G005082P00LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogArgument = N3.frac (299948578681217989734638412359491107321201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (299948578681217989734638412359491107321201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (299948578681217989734638412359491107321201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK) = N3.frac (299948578681217989734638412359491107321201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : (1298375267129 : Int) * 254007418613195194874224211725860050000000 ≤ (299948578681217989734638412359491107321201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (299948578681217989734638412359491107321201 : Int) * 1099511627776 < ((1298375267129 : Int)+1) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK)) = N3.frac (1298375267129) 1099511627776 := root129_rdn_cert (1298375267129 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P00LogDown = N3.frac (1298375267129) (1099511627776) := by simp only [q11EdgeS005G005082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1298375267129 : Int) * 1099511627776 = (1298375267129 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK)) = q11EdgeS005G005082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P00LogUp_exact : rup (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK) = q11EdgeS005G005082P00LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G005082P00LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G005082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G005082P00LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogArgument = N3.frac (299948578681217989734638412359491107321201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (127003709306597597437112105862930025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (254007418613195194874224211725860050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (299948578681217989734638412359491107321201 : Int) * 1 * (254007418613195194874224211725860050000000 : Int) = (299948578681217989734638412359491107321201 : Int) * 127003709306597597437112105862930025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK) = N3.frac (299948578681217989734638412359491107321201) (254007418613195194874224211725860050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (254007418613195194874224211725860050000000 : Nat) := by decide +kernel
  have hInt17 : ((1298375267130 : Int)-1) * 254007418613195194874224211725860050000000 < (299948578681217989734638412359491107321201 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (299948578681217989734638412359491107321201 : Int) * 1099511627776 ≤ (1298375267130 : Int) * 254007418613195194874224211725860050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK)) = N3.frac (1298375267130) 1099511627776 := root129_rup_cert (1298375267130 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G005082P00LogUp = N3.frac (649187633565) (549755813888) := by simp only [q11EdgeS005G005082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1298375267130 : Int) * 549755813888 = (649187633565 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G005082P00LogArgument / pow2z q11EdgeS005G005082P00LogK)) = q11EdgeS005G005082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G005082P00LogY_exact : logCoordinate q11EdgeS005G005082P00LogDown = q11EdgeS005G005082P00LogY := by
  have hBridge1 : q11EdgeS005G005082P00LogDown = N3.frac (1298375267129) (1099511627776) := by simp only [q11EdgeS005G005082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1298375267129 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (198863639353 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G005082P00LogDown - (1 : Rat)) = N3.frac (198863639353) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1298375267129 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2397886894905 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G005082P00LogDown + (1 : Rat)) = N3.frac (2397886894905) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (198863639353 : Int) * 1099511627776 * (2397886894905 : Int) = (198863639353 : Int) * 1099511627776 * (2397886894905 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G005082P00LogDown - (1 : Rat)) / (q11EdgeS005G005082P00LogDown + (1 : Rat))) = N3.frac (198863639353) (2397886894905) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G005082P00LogDown = ((q11EdgeS005G005082P00LogDown - (1 : Rat)) / (q11EdgeS005G005082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G005082P00LogDown = N3.frac (198863639353) (2397886894905) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (198863639353 : Int) * 2397886894905 = (198863639353 : Int) * 2397886894905 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G005082P00LogDown = q11EdgeS005G005082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G005082P00LogH0 : Rat := ((53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852 : Rat) / 53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125)
def q11EdgeS005G005082P00LogH1 : Rat := ((3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103 : Rat) / 9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125)
def q11EdgeS005G005082P00LogH2 : Rat := ((326881361044166021148445110344163991064791521137474200895149528270099943392 : Rat) / 1626373842154599857264822276142675580488960085158528300506534523904220203125)
def q11EdgeS005G005082P00LogH3 : Rat := ((40625152074879610907816258263276372902026564605663 : Rat) / 282854434836243038015961478149996528831566892133125)
def q11EdgeS005G005082P00LogH4 : Rat := ((785239480146161087862676 : Rat) / 7027608574258729740505475)
def q11EdgeS005G005082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P00LogP1 : Rat := ((39546747056720050258609 : Rat) / 5749861560757142514959025)
def q11EdgeS005G005082P00LogP2 : Rat := ((1563945202768195958026153491185130887778614881 : Rat) / 33060907967872562884982510433116477395897428950625)
def q11EdgeS005G005082P00LogP3 : Rat := ((61848945344444595701205429590786817217746986122585045738603865760529 : Rat) / 190095643888199983316667538769923119797410919044503307851413126170623140625)
def q11EdgeS005G005082P00LogP4 : Rat := ((2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161 : Rat) / 1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625)
def q11EdgeS005G005082P00LogP5 : Rat := ((96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049 : Rat) / 6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625)
def q11EdgeS005G005082P00LogP6 : Rat := ((3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841 : Rat) / 36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625)
theorem q11EdgeS005G005082P00LogH6_exact : hsum (q11EdgeS005G005082P00LogY ^ 2) 6 0 = q11EdgeS005G005082P00LogH6 := by
  have hBridge1 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge8 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G005082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G005082P00LogH5_exact : hsum (q11EdgeS005G005082P00LogY ^ 2) 5 1 = q11EdgeS005G005082P00LogH5 := by
  have hBridge1 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge8 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39546747056720050258609 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 5749861560757142514959025 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH6)) = q11EdgeS005G005082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 5 0 q11EdgeS005G005082P00LogH6 q11EdgeS005G005082P00LogH5 q11EdgeS005G005082P00LogH6_exact hBridge32
theorem q11EdgeS005G005082P00LogH4_exact : hsum (q11EdgeS005G005082P00LogY ^ 2) 4 2 = q11EdgeS005G005082P00LogH4 := by
  have hBridge1 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge8 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogH4 = N3.frac (785239480146161087862676) (7027608574258729740505475) := by simp only [q11EdgeS005G005082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (63248477168328567664549275 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39546747056720050258609 : Int) * (1 : Int) * (63248477168328567664549275 : Int) = (39546747056720050258609 : Int) * 5749861560757142514959025 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH5) = N3.frac (39546747056720050258609) (63248477168328567664549275) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (63248477168328567664549275 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7027608574258729740505475 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 63248477168328567664549275 + (39546747056720050258609 : Int) * 9) * (7027608574258729740505475 : Int) = (785239480146161087862676 : Int) * 9 * 63248477168328567664549275 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH5)) = N3.frac (785239480146161087862676) (7027608574258729740505475) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7027608574258729740505475 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7027608574258729740505475 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (785239480146161087862676 : Int) * 7027608574258729740505475 = (785239480146161087862676 : Int) * 7027608574258729740505475 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH5)) = q11EdgeS005G005082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 4 1 q11EdgeS005G005082P00LogH5 q11EdgeS005G005082P00LogH4 q11EdgeS005G005082P00LogH5_exact hBridge32
theorem q11EdgeS005G005082P00LogH3_exact : hsum (q11EdgeS005G005082P00LogY ^ 2) 3 3 = q11EdgeS005G005082P00LogH3 := by
  have hBridge1 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge8 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogH3 = N3.frac (40625152074879610907816258263276372902026564605663) (282854434836243038015961478149996528831566892133125) := by simp only [q11EdgeS005G005082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P00LogH4 = N3.frac (785239480146161087862676) (7027608574258729740505475) := by simp only [q11EdgeS005G005082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7027608574258729740505475 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (40407776405177576859423068307142361261652413161875 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39546747056720050258609 : Int) * (785239480146161087862676 : Int) * (40407776405177576859423068307142361261652413161875 : Int) = (31053667100290578341884279447715948624878777684 : Int) * 5749861560757142514959025 * 7027608574258729740505475 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH4) = N3.frac (31053667100290578341884279447715948624878777684) (40407776405177576859423068307142361261652413161875) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (40407776405177576859423068307142361261652413161875 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (282854434836243038015961478149996528831566892133125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 40407776405177576859423068307142361261652413161875 + (31053667100290578341884279447715948624878777684 : Int) * 7) * (282854434836243038015961478149996528831566892133125 : Int) = (40625152074879610907816258263276372902026564605663 : Int) * 7 * 40407776405177576859423068307142361261652413161875 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH4)) = N3.frac (40625152074879610907816258263276372902026564605663) (282854434836243038015961478149996528831566892133125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (282854434836243038015961478149996528831566892133125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (282854434836243038015961478149996528831566892133125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (40625152074879610907816258263276372902026564605663 : Int) * 282854434836243038015961478149996528831566892133125 = (40625152074879610907816258263276372902026564605663 : Int) * 282854434836243038015961478149996528831566892133125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH4)) = q11EdgeS005G005082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 3 2 q11EdgeS005G005082P00LogH4 q11EdgeS005G005082P00LogH3 q11EdgeS005G005082P00LogH4_exact hBridge32
theorem q11EdgeS005G005082P00LogH2_exact : hsum (q11EdgeS005G005082P00LogY ^ 2) 2 4 = q11EdgeS005G005082P00LogH2 := by
  have hBridge1 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge8 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogH2 = N3.frac (326881361044166021148445110344163991064791521137474200895149528270099943392) (1626373842154599857264822276142675580488960085158528300506534523904220203125) := by simp only [q11EdgeS005G005082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P00LogH3 = N3.frac (40625152074879610907816258263276372902026564605663) (282854434836243038015961478149996528831566892133125) := by simp only [q11EdgeS005G005082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (282854434836243038015961478149996528831566892133125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39546747056720050258609 : Int) * (40625152074879610907816258263276372902026564605663 : Int) * (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) = (1606592613246049695480655115628874966999504105768540793842623489255902767 : Int) * 5749861560757142514959025 * 282854434836243038015961478149996528831566892133125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH3) = N3.frac (1606592613246049695480655115628874966999504105768540793842623489255902767) (1626373842154599857264822276142675580488960085158528300506534523904220203125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1626373842154599857264822276142675580488960085158528300506534523904220203125 + (1606592613246049695480655115628874966999504105768540793842623489255902767 : Int) * 5) * (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) = (326881361044166021148445110344163991064791521137474200895149528270099943392 : Int) * 5 * 1626373842154599857264822276142675580488960085158528300506534523904220203125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH3)) = N3.frac (326881361044166021148445110344163991064791521137474200895149528270099943392) (1626373842154599857264822276142675580488960085158528300506534523904220203125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (326881361044166021148445110344163991064791521137474200895149528270099943392 : Int) * 1626373842154599857264822276142675580488960085158528300506534523904220203125 = (326881361044166021148445110344163991064791521137474200895149528270099943392 : Int) * 1626373842154599857264822276142675580488960085158528300506534523904220203125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH3)) = q11EdgeS005G005082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 2 3 q11EdgeS005G005082P00LogH3 q11EdgeS005G005082P00LogH2 q11EdgeS005G005082P00LogH3_exact hBridge32
theorem q11EdgeS005G005082P00LogH1_exact : hsum (q11EdgeS005G005082P00LogY ^ 2) 1 5 = q11EdgeS005G005082P00LogH1 := by
  have hBridge1 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge8 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogH1 = N3.frac (3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103) (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125) := by simp only [q11EdgeS005G005082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P00LogH2 = N3.frac (326881361044166021148445110344163991064791521137474200895149528270099943392) (1626373842154599857264822276142675580488960085158528300506534523904220203125) := by simp only [q11EdgeS005G005082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1626373842154599857264822276142675580488960085158528300506534523904220203125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39546747056720050258609 : Int) * (326881361044166021148445110344163991064791521137474200895149528270099943392 : Int) * (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) = (12927094502770016691381819048279330925304311216557278325595915959990981746287952474593685860661728 : Int) * 5749861560757142514959025 * 1626373842154599857264822276142675580488960085158528300506534523904220203125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH2) = N3.frac (12927094502770016691381819048279330925304311216557278325595915959990981746287952474593685860661728) (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 + (12927094502770016691381819048279330925304311216557278325595915959990981746287952474593685860661728 : Int) * 3) * (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) = (3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103 : Int) * 3 * 9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH2)) = N3.frac (3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103) (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103 : Int) * 9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 = (3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103 : Int) * 9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH2)) = q11EdgeS005G005082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 1 4 q11EdgeS005G005082P00LogH2 q11EdgeS005G005082P00LogH1 q11EdgeS005G005082P00LogH2_exact hBridge32
theorem q11EdgeS005G005082P00LogH0_exact : hsum (q11EdgeS005G005082P00LogY ^ 2) 0 6 = q11EdgeS005G005082P00LogH0 := by
  have hBridge1 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge6 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge8 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G005082P00LogH0 = N3.frac (53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852) (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125) := by simp only [q11EdgeS005G005082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G005082P00LogH1 = N3.frac (3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103) (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125) := by simp only [q11EdgeS005G005082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (39546747056720050258609 : Int) * (3130068573977982709218379963178385739538444775584190084310815429114857479737535628004892998044646103 : Int) * (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) = (123784030165295712600757622167559039588666994277006464773820192899567182885939787185746803830406396456336543525793034050727 : Int) * 5749861560757142514959025 * 9351424438425638077580994432390319225839421393102898417955658539464599493973743026590897936551953125 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH1) = N3.frac (123784030165295712600757622167559039588666994277006464773820192899567182885939787185746803830406396456336543525793034050727) (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 + (123784030165295712600757622167559039588666994277006464773820192899567182885939787185746803830406396456336543525793034050727 : Int) * 1) * (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) = (53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852 : Int) * 1 * 53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH1)) = N3.frac (53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852) (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852 : Int) * 53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 = (53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852 : Int) * 53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G005082P00LogY ^ 2) * q11EdgeS005G005082P00LogH1)) = q11EdgeS005G005082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 0 5 q11EdgeS005G005082P00LogH1 q11EdgeS005G005082P00LogH0 q11EdgeS005G005082P00LogH1_exact hBridge32
theorem q11EdgeS005G005082P00LogP0_exact : (q11EdgeS005G005082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P00LogP0 := by
  have hBridge1 : q11EdgeS005G005082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G005082P00LogP1_exact : (q11EdgeS005G005082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P00LogP1 := by
  have hBridge1 : q11EdgeS005G005082P00LogP1 = N3.frac (39546747056720050258609) (5749861560757142514959025) := by simp only [q11EdgeS005G005082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge10 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (39546747056720050258609 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 1 * 5749861560757142514959025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogP0 * (q11EdgeS005G005082P00LogY ^ 2)) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (39546747056720050258609 : Int) * 5749861560757142514959025 = (39546747056720050258609 : Int) * 5749861560757142514959025 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P00LogP0 * (q11EdgeS005G005082P00LogY ^ 2)) = q11EdgeS005G005082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 0 q11EdgeS005G005082P00LogP0 q11EdgeS005G005082P00LogP1 q11EdgeS005G005082P00LogP0_exact hBridge19
theorem q11EdgeS005G005082P00LogP2_exact : (q11EdgeS005G005082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P00LogP2 := by
  have hBridge1 : q11EdgeS005G005082P00LogP2 = N3.frac (1563945202768195958026153491185130887778614881) (33060907967872562884982510433116477395897428950625) := by simp only [q11EdgeS005G005082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P00LogP1 = N3.frac (39546747056720050258609) (5749861560757142514959025) := by simp only [q11EdgeS005G005082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge10 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge9.trans hBridge8
  have hInt11 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (33060907967872562884982510433116477395897428950625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (39546747056720050258609 : Int) * (39546747056720050258609 : Int) * (33060907967872562884982510433116477395897428950625 : Int) = (1563945202768195958026153491185130887778614881 : Int) * 5749861560757142514959025 * 5749861560757142514959025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogP1 * (q11EdgeS005G005082P00LogY ^ 2)) = N3.frac (1563945202768195958026153491185130887778614881) (33060907967872562884982510433116477395897428950625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (33060907967872562884982510433116477395897428950625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (33060907967872562884982510433116477395897428950625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1563945202768195958026153491185130887778614881 : Int) * 33060907967872562884982510433116477395897428950625 = (1563945202768195958026153491185130887778614881 : Int) * 33060907967872562884982510433116477395897428950625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P00LogP1 * (q11EdgeS005G005082P00LogY ^ 2)) = q11EdgeS005G005082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 1 q11EdgeS005G005082P00LogP1 q11EdgeS005G005082P00LogP2 q11EdgeS005G005082P00LogP1_exact hBridge19
theorem q11EdgeS005G005082P00LogP3_exact : (q11EdgeS005G005082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P00LogP3 := by
  have hBridge1 : q11EdgeS005G005082P00LogP3 = N3.frac (61848945344444595701205429590786817217746986122585045738603865760529) (190095643888199983316667538769923119797410919044503307851413126170623140625) := by simp only [q11EdgeS005G005082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P00LogP2 = N3.frac (1563945202768195958026153491185130887778614881) (33060907967872562884982510433116477395897428950625) := by simp only [q11EdgeS005G005082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge10 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge9.trans hBridge8
  have hInt11 : (33060907967872562884982510433116477395897428950625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (190095643888199983316667538769923119797410919044503307851413126170623140625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1563945202768195958026153491185130887778614881 : Int) * (39546747056720050258609 : Int) * (190095643888199983316667538769923119797410919044503307851413126170623140625 : Int) = (61848945344444595701205429590786817217746986122585045738603865760529 : Int) * 33060907967872562884982510433116477395897428950625 * 5749861560757142514959025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogP2 * (q11EdgeS005G005082P00LogY ^ 2)) = N3.frac (61848945344444595701205429590786817217746986122585045738603865760529) (190095643888199983316667538769923119797410919044503307851413126170623140625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (190095643888199983316667538769923119797410919044503307851413126170623140625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (190095643888199983316667538769923119797410919044503307851413126170623140625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (61848945344444595701205429590786817217746986122585045738603865760529 : Int) * 190095643888199983316667538769923119797410919044503307851413126170623140625 = (61848945344444595701205429590786817217746986122585045738603865760529 : Int) * 190095643888199983316667538769923119797410919044503307851413126170623140625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P00LogP2 * (q11EdgeS005G005082P00LogY ^ 2)) = q11EdgeS005G005082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 2 q11EdgeS005G005082P00LogP2 q11EdgeS005G005082P00LogP3 q11EdgeS005G005082P00LogP2_exact hBridge19
theorem q11EdgeS005G005082P00LogP4_exact : (q11EdgeS005G005082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P00LogP4 := by
  have hBridge1 : q11EdgeS005G005082P00LogP4 = N3.frac (2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161) (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625) := by simp only [q11EdgeS005G005082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P00LogP3 = N3.frac (61848945344444595701205429590786817217746986122585045738603865760529) (190095643888199983316667538769923119797410919044503307851413126170623140625) := by simp only [q11EdgeS005G005082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge10 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge9.trans hBridge8
  have hInt11 : (190095643888199983316667538769923119797410919044503307851413126170623140625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (61848945344444595701205429590786817217746986122585045738603865760529 : Int) * (39546747056720050258609 : Int) * (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 : Int) = (2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161 : Int) * 190095643888199983316667538769923119797410919044503307851413126170623140625 * 5749861560757142514959025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogP3 * (q11EdgeS005G005082P00LogY ^ 2)) = N3.frac (2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161) (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161 : Int) * 1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 = (2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161 : Int) * 1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P00LogP3 * (q11EdgeS005G005082P00LogY ^ 2)) = q11EdgeS005G005082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 3 q11EdgeS005G005082P00LogP3 q11EdgeS005G005082P00LogP4 q11EdgeS005G005082P00LogP3_exact hBridge19
theorem q11EdgeS005G005082P00LogP5_exact : (q11EdgeS005G005082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P00LogP5 := by
  have hBridge1 : q11EdgeS005G005082P00LogP5 = N3.frac (96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049) (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625) := by simp only [q11EdgeS005G005082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P00LogP4 = N3.frac (2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161) (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625) := by simp only [q11EdgeS005G005082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge10 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge9.trans hBridge8
  have hInt11 : (1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2445924597261653570091717316036789267799426723177639743894655470175097238708100026914644161 : Int) * (39546747056720050258609 : Int) * (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 : Int) = (96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049 : Int) * 1093023635660139515561414933656011338085127175817221893007804244872485655139788145965169888687890625 * 5749861560757142514959025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogP4 * (q11EdgeS005G005082P00LogY ^ 2)) = N3.frac (96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049) (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049 : Int) * 6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 = (96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049 : Int) * 6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P00LogP4 * (q11EdgeS005G005082P00LogY ^ 2)) = q11EdgeS005G005082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 4 q11EdgeS005G005082P00LogP4 q11EdgeS005G005082P00LogP5 q11EdgeS005G005082P00LogP4_exact hBridge19
theorem q11EdgeS005G005082P00LogP6_exact : (q11EdgeS005G005082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P00LogP6 := by
  have hBridge1 : q11EdgeS005G005082P00LogP6 = N3.frac (3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841) (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625) := by simp only [q11EdgeS005G005082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G005082P00LogP5 = N3.frac (96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049) (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625) := by simp only [q11EdgeS005G005082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge8 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge10 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge9.trans hBridge8
  have hInt11 : (6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (96728361367716472623512879244345626725300587858550064475260565141118905729545819235983713966757269404497261832049 : Int) * (39546747056720050258609 : Int) * (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 : Int) = (3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841 : Int) * 6284734587681256089176976620830526978956578348422539158011066885953011523664119151329111215519884154814371721668435556640625 * 5749861560757142514959025 := by decide +kernel
  have hBridge15 : (q11EdgeS005G005082P00LogP5 * (q11EdgeS005G005082P00LogY ^ 2)) = N3.frac (3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841) (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841 : Int) * 36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 = (3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841 : Int) * 36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 := by decide +kernel
  have hBridge19 : (q11EdgeS005G005082P00LogP5 * (q11EdgeS005G005082P00LogY ^ 2)) = q11EdgeS005G005082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00LogY ^ 2) 5 q11EdgeS005G005082P00LogP5 q11EdgeS005G005082P00LogP6 q11EdgeS005G005082P00LogP5_exact hBridge19
def q11EdgeS005G005082P00LogPositive : QI := ⟨((944914534105 : Rat) / 1099511627776), ((944914534107 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P00LogPositive_exact : logPos q11EdgeS005G005082P00LogArgument q11EdgeS005G005082P00LogK = q11EdgeS005G005082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G005082P00LogArgument q11EdgeS005G005082P00LogK q11EdgeS005G005082P00LogDown q11EdgeS005G005082P00LogUp q11EdgeS005G005082P00LogY q11EdgeS005G005082P00LogH0 q11EdgeS005G005082P00LogP6 q11EdgeS005G005082P00LogPositive
    q11EdgeS005G005082P00LogDown_exact q11EdgeS005G005082P00LogUp_exact q11EdgeS005G005082P00LogY_exact q11EdgeS005G005082P00LogH0_exact q11EdgeS005G005082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P00LogDown = N3.frac (1298375267129) (1099511627776) := by simp only [q11EdgeS005G005082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P00LogUp = N3.frac (649187633565) (549755813888) := by simp only [q11EdgeS005G005082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P00LogY = N3.frac (198863639353) (2397886894905) := by simp only [q11EdgeS005G005082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G005082P00LogH0 = N3.frac (53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852) (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125) := by simp only [q11EdgeS005G005082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P00LogP6 = N3.frac (3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841) (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625) := by simp only [q11EdgeS005G005082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1298375267129 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G005082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2397886894905 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2397886894905 ≤ (198863639353 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G005082P00LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (198863639353 : Int) * (53893179946993820031114890933717623192883837308558730372201836883830887996456736970779253869944970832090405717800186129753852 : Int) * (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 : Int) = (10717393900565310683187418909150750846169999778551949536957113546590279067569109282824227240967166245508930761756065307023642886790537756 : Int) * 2397886894905 * 53769395916828524318514133311550064153295170314281723907428016690931320813570797183593507066114564435634069174274393095703125 := by decide +kernel
  have hBridge21 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0) = N3.frac (10717393900565310683187418909150750846169999778551949536957113546590279067569109282824227240967166245508930761756065307023642886790537756) (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (10717393900565310683187418909150750846169999778551949536957113546590279067569109282824227240967166245508930761756065307023642886790537756 : Int) * (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 : Int) = (21434787801130621366374837818301501692339999557103899073914227093180558135138218565648454481934332491017861523512130614047285773581075512 : Int) * 1 * 128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) = N3.frac (21434787801130621366374837818301501692339999557103899073914227093180558135138218565648454481934332491017861523512130614047285773581075512) (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (86650889267263525421120802588678739416869657768391504992357577993936228350596664997862580676682973458883686980321319422470715203878068954831468032214283447265625 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (198863639353 : Int) * (3825292040220094828784261604690758635739189200634714976806429638764625303518379817737925668531788965729176819580483894007543267574359841 : Int) * (86650889267263525421120802588678739416869657768391504992357577993936228350596664997862580676682973458883686980321319422470715203878068954831468032214283447265625 : Int) = (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873 : Int) * 2397886894905 * 36136353825269343671241587163120423241383158723307049505799041325085992964017526910686188029397508893627966687401232182710532834049943616738525390625 := by decide +kernel
  have hBridge31 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) = N3.frac (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873) (86650889267263525421120802588678739416869657768391504992357577993936228350596664997862580676682973458883686980321319422470715203878068954831468032214283447265625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2397886894905 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (198863639353 : Int) * (198863639353 : Int) * (5749861560757142514959025 : Int) = (39546747056720050258609 : Int) * 2397886894905 * 2397886894905 := by decide +kernel
  have hBridge36 : (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) = N3.frac (39546747056720050258609) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G005082P00LogY ^ 2) = (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogY) := pow_two q11EdgeS005G005082P00LogY
  have hBridge38 : (q11EdgeS005G005082P00LogY ^ 2) = N3.frac (39546747056720050258609) (5749861560757142514959025) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 5749861560757142514959025 - (39546747056720050258609 : Int) * 1) * (5749861560757142514959025 : Int) = (5710314813700422464700416 : Int) * 1 * 5749861560757142514959025 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2)) = N3.frac (5710314813700422464700416) (5749861560757142514959025) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (86650889267263525421120802588678739416869657768391504992357577993936228350596664997862580676682973458883686980321319422470715203878068954831468032214283447265625 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (5749861560757142514959025 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (86054916518375099573454122946624233022854462988963539204111866856002771837564765858892343894819557387665677253514217926532745638026394776619707478835200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (5710314813700422464700416 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873 : Int) * 5749861560757142514959025 * (86054916518375099573454122946624233022854462988963539204111866856002771837564765858892343894819557387665677253514217926532745638026394776619707478835200000000000 : Int) = (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873 : Int) * 86650889267263525421120802588678739416869657768391504992357577993936228350596664997862580676682973458883686980321319422470715203878068954831468032214283447265625 * (5710314813700422464700416 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))) = N3.frac (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873) (86054916518375099573454122946624233022854462988963539204111866856002771837564765858892343894819557387665677253514217926532745638026394776619707478835200000000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (86054916518375099573454122946624233022854462988963539204111866856002771837564765858892343894819557387665677253514217926532745638026394776619707478835200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873 : Int) * (43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 : Int) = (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873 : Int) * 1 * 86054916518375099573454122946624233022854462988963539204111866856002771837564765858892343894819557387665677253514217926532745638026394776619707478835200000000000 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2)))) = N3.frac (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873) (43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge60 : (q11EdgeS005G005082P00LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G005082P00LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge61 : (q11EdgeS005G005082P00LogK : Rat) = N3.frac (1) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G005082P00LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((649187633565 : Int) * 1099511627776 - (1298375267129 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G005082P00LogUp - q11EdgeS005G005082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1298375267129 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1298375267129 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1298375267129 : Int) = (1 : Int) * 1099511627776 * (1298375267129 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G005082P00LogUp - q11EdgeS005G005082P00LogDown) / q11EdgeS005G005082P00LogDown) = N3.frac (1) (1298375267129) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (3313114285957441333577983733445032971379896825075096259358306873956106715746243485567355239950552959425128574260297390171510707064016198899858737935155200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((21434787801130621366374837818301501692339999557103899073914227093180558135138218565648454481934332491017861523512130614047285773581075512 : Int) * 43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 - (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873 : Int) * 128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125) * (3313114285957441333577983733445032971379896825075096259358306873956106715746243485567355239950552959425128574260297390171510707064016198899858737935155200000000000 : Int) = (550797238391887240287116475131380915371611931423174050942058823199043903405744610987928910454371622887717876434853535182182845749272936373367494218292642469597243 : Int) * 128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 * 43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) = N3.frac (550797238391887240287116475131380915371611931423174050942058823199043903405744610987928910454371622887717876434853535182182845749272936373367494218292642469597243) (3313114285957441333577983733445032971379896825075096259358306873956106715746243485567355239950552959425128574260297390171510707064016198899858737935155200000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G005082P00LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (3313114285957441333577983733445032971379896825075096259358306873956106715746243485567355239950552959425128574260297390171510707064016198899858737935155200000000000 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((550797238391887240287116475131380915371611931423174050942058823199043903405744610987928910454371622887717876434853535182182845749272936373367494218292642469597243 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 3313114285957441333577983733445032971379896825075096259358306873956106715746243485567355239950552959425128574260297390171510707064016198899858737935155200000000000) * (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 : Int) = (27805401021251602584535719879674086111459765263047007270654575602185362711043994847924940133454629392405945561194803936524565358677011539847780067735215900611570675253091 : Int) * 3313114285957441333577983733445032971379896825075096259358306873956106715746243485567355239950552959425128574260297390171510707064016198899858737935155200000000000 * 1000000000000000000000 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) + ((q11EdgeS005G005082P00LogK : Rat) * L2.lo)) = N3.frac (27805401021251602584535719879674086111459765263047007270654575602185362711043994847924940133454629392405945561194803936524565358677011539847780067735215900611570675253091) (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((21434787801130621366374837818301501692339999557103899073914227093180558135138218565648454481934332491017861523512130614047285773581075512 : Int) * 43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 + (760711496706230508774813683197628078429608417763654317839581583374858514813057246081508722417227101896671895718620897855141162224450674530470422873 : Int) * 128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125) * (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 : Int) = (110159447678400877971521846925946447335764873229450442127678885192798239793916867839842024254053635046194025881709124530824702673508525622470011924434066982943937 : Int) * 128932929815921535813455136329790008304998503868846135915773070607819817938263677243952553868484629457559121867130801766708936903955078125 * 43027458259187549786727061473312116511427231494481769602055933428001385918782382929446171947409778693832838626757108963266372819013197388309853739417600000000000 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) = N3.frac (110159447678400877971521846925946447335764873229450442127678885192798239793916867839842024254053635046194025881709124530824702673508525622470011924434066982943937) (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1298375267129 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((110159447678400877971521846925946447335764873229450442127678885192798239793916867839842024254053635046194025881709124530824702673508525622470011924434066982943937 : Int) * 1298375267129 + (1 : Int) * 662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000) * (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 : Int) = (110159447678911225691450844472727932709788248692460524196876771927454541580987614938890948390203372589235805380449865838795492792776925253828038777031826982943937 : Int) * 662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 * 1298375267129 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) + ((q11EdgeS005G005082P00LogUp - q11EdgeS005G005082P00LogDown) / q11EdgeS005G005082P00LogDown)) = N3.frac (110159447678911225691450844472727932709788248692460524196876771927454541580987614938890948390203372589235805380449865838795492792776925253828038777031826982943937) (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G005082P00LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((110159447678911225691450844472727932709788248692460524196876771927454541580987614938890948390203372589235805380449865838795492792776925253828038777031826982943937 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000) * (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 : Int) = (27805401021277665945604575949187916087152219323326046362585287841084814866889226982499959061310014973890598937243108106165383198412089540687078997168131024088350955896989 : Int) * 662622857191488266715596746689006594275979365015019251871661374791221343149248697113471047990110591885025714852059478034302141412803239779971747587031040000000000 * 500000000000000000000 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) + ((q11EdgeS005G005082P00LogUp - q11EdgeS005G005082P00LogDown) / q11EdgeS005G005082P00LogDown)) + ((q11EdgeS005G005082P00LogK : Rat) * L2.hi)) = N3.frac (27805401021277665945604575949187916087152219323326046362585287841084814866889226982499959061310014973890598937243108106165383198412089540687078997168131024088350955896989) (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 : Nat) := by decide +kernel
  have hInt113 : (944914534105 : Int) * 32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 ≤ (27805401021251602584535719879674086111459765263047007270654575602185362711043994847924940133454629392405945561194803936524565358677011539847780067735215900611570675253091 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (27805401021251602584535719879674086111459765263047007270654575602185362711043994847924940133454629392405945561194803936524565358677011539847780067735215900611570675253091 : Int) * 1099511627776 < ((944914534105 : Int)+1) * 32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) + ((q11EdgeS005G005082P00LogK : Rat) * L2.lo))) = N3.frac (944914534105) 1099511627776 := root129_rdn_cert (944914534105 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 : Nat) := by decide +kernel
  have hInt117 : ((944914534107 : Int)-1) * 32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 < (27805401021277665945604575949187916087152219323326046362585287841084814866889226982499959061310014973890598937243108106165383198412089540687078997168131024088350955896989 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (27805401021277665945604575949187916087152219323326046362585287841084814866889226982499959061310014973890598937243108106165383198412089540687078997168131024088350955896989 : Int) * 1099511627776 ≤ (944914534107 : Int) * 32354631698803138023222497396924150111131804932373986907795965565977604645959409038743703515142118744386021233010716700893659248672033192381432987648000000000000000000000 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) + ((q11EdgeS005G005082P00LogUp - q11EdgeS005G005082P00LogDown) / q11EdgeS005G005082P00LogDown)) + ((q11EdgeS005G005082P00LogK : Rat) * L2.hi))) = N3.frac (944914534107) 1099511627776 := root129_rup_cert (944914534107 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G005082P00LogPositive.lo = N3.frac (944914534105) (1099511627776) := by simp only [q11EdgeS005G005082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G005082P00LogPositive.hi = N3.frac (944914534107) (1099511627776) := by simp only [q11EdgeS005G005082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (944914534105 : Int) * 1099511627776 = (944914534105 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) - ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) + ((q11EdgeS005G005082P00LogK : Rat) * L2.lo))) = q11EdgeS005G005082P00LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (944914534107 : Int) * 1099511627776 = (944914534107 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogH0)) + ((2 : Rat) * ((q11EdgeS005G005082P00LogY * q11EdgeS005G005082P00LogP6) / ((1 : Rat) - (q11EdgeS005G005082P00LogY ^ 2))))) + ((q11EdgeS005G005082P00LogUp - q11EdgeS005G005082P00LogDown) / q11EdgeS005G005082P00LogDown)) + ((q11EdgeS005G005082P00LogK : Rat) * L2.hi))) = q11EdgeS005G005082P00LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G005082P00LogValue : QI := ⟨((944914534105 : Rat) / 1099511627776), ((944914534107 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G005082P00LogValue_exact : logI q11EdgeS005G005082P00LogArgument = q11EdgeS005G005082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G005082P00LogArgument q11EdgeS005G005082P00LogK q11EdgeS005G005082P00LogPositive q11EdgeS005G005082P00LogValue q11EdgeS005G005082P00LogK_exact q11EdgeS005G005082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P00LogArgument = N3.frac (299948578681217989734638412359491107321201) (127003709306597597437112105862930025000000) := by simp only [q11EdgeS005G005082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (127003709306597597437112105862930025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 127003709306597597437112105862930025000000 < (299948578681217989734638412359491107321201 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G005082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P00LogPositive.lo = N3.frac (944914534105) (1099511627776) := by simp only [q11EdgeS005G005082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G005082P00LogPositive.hi = N3.frac (944914534107) (1099511627776) := by simp only [q11EdgeS005G005082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G005082P00LogValue.lo = N3.frac (944914534105) (1099511627776) := by simp only [q11EdgeS005G005082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G005082P00LogValue.hi = N3.frac (944914534107) (1099511627776) := by simp only [q11EdgeS005G005082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (944914534105 : Int) * 1099511627776 = (944914534105 : Int) * 1099511627776 := by decide +kernel
  have hBridge16 : q11EdgeS005G005082P00LogPositive.lo = q11EdgeS005G005082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (944914534107 : Int) * 1099511627776 = (944914534107 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G005082P00LogPositive.hi = q11EdgeS005G005082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G005082P00AtanMagnitude : Rat := ((122899468564306983117 : Rat) / 134993853490000000000)
def q11EdgeS005G005082P00AtanReduced : Rat := ((122899468564306983117 : Rat) / 134993853490000000000)
def q11EdgeS005G005082P00AtanRatio : Rat := ((86616313787227932468 : Rat) / 908673819652920949351)
def q11EdgeS005G005082P00AtanDown : Rat := ((104807293997 : Rat) / 1099511627776)
def q11EdgeS005G005082P00AtanUp : Rat := ((52403646999 : Rat) / 549755813888)
def q11EdgeS005G005082P00AtanIndex : Nat := 3
theorem q11EdgeS005G005082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G005082P00AtanArgument = q11EdgeS005G005082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G005082P00AtanArgument = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 134993853490000000000 ≤ (122899468564306983117 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G005082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P00AtanMagnitude = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (122899468564306983117 : Int) * 134993853490000000000 = (122899468564306983117 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P00AtanArgument = q11EdgeS005G005082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G005082P00AtanMagnitude = q11EdgeS005G005082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G005082P00AtanMagnitude = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (122899468564306983117 : Int) * 1 ≤ (1 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G005082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G005082P00AtanReduced = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (122899468564306983117 : Int) * 134993853490000000000 = (122899468564306983117 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G005082P00AtanMagnitude = q11EdgeS005G005082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G005082P00AtanIndex_exact : atIdx q11EdgeS005G005082P00AtanReduced = q11EdgeS005G005082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G005082P00AtanReduced = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 134993853490000000000 ≤ (122899468564306983117 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P00AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 134993853490000000000 ≤ (122899468564306983117 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P00AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 134993853490000000000 ≤ (122899468564306983117 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G005082P00AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G005082P00AtanIndex]
theorem q11EdgeS005G005082P00AtanRatio_exact : (q11EdgeS005G005082P00AtanReduced - (q11EdgeS005G005082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G005082P00AtanReduced * ((q11EdgeS005G005082P00AtanIndex : Rat) / 4)) = q11EdgeS005G005082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G005082P00AtanReduced = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G005082P00AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G005082P00AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G005082P00AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((122899468564306983117 : Int) * 4 - (3 : Int) * 134993853490000000000) * (134993853490000000000 : Int) = (21654078446806983117 : Int) * 134993853490000000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G005082P00AtanReduced - ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (21654078446806983117) (134993853490000000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (122899468564306983117 : Int) * (3 : Int) * (539975413960000000000 : Int) = (368698405692920949351 : Int) * 134993853490000000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G005082P00AtanReduced * ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (368698405692920949351) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 539975413960000000000 + (368698405692920949351 : Int) * 1) * (539975413960000000000 : Int) = (908673819652920949351 : Int) * 1 * 539975413960000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G005082P00AtanReduced * ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (908673819652920949351) (539975413960000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (134993853490000000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (539975413960000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (908673819652920949351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (908673819652920949351 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (21654078446806983117 : Int) * 539975413960000000000 * (908673819652920949351 : Int) = (86616313787227932468 : Int) * 134993853490000000000 * (908673819652920949351 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G005082P00AtanReduced - ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P00AtanReduced * ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (86616313787227932468) (908673819652920949351) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G005082P00AtanRatio = N3.frac (86616313787227932468) (908673819652920949351) := by simp only [q11EdgeS005G005082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (908673819652920949351 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (908673819652920949351 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (86616313787227932468 : Int) * 908673819652920949351 = (86616313787227932468 : Int) * 908673819652920949351 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G005082P00AtanReduced - ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G005082P00AtanReduced * ((q11EdgeS005G005082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G005082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G005082P00AtanDown_exact : rdn q11EdgeS005G005082P00AtanRatio = q11EdgeS005G005082P00AtanDown := by
  have hBridge1 : q11EdgeS005G005082P00AtanRatio = N3.frac (86616313787227932468) (908673819652920949351) := by simp only [q11EdgeS005G005082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (908673819652920949351 : Nat) := by decide +kernel
  have hInt3 : (104807293997 : Int) * 908673819652920949351 ≤ (86616313787227932468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (86616313787227932468 : Int) * 1099511627776 < ((104807293997 : Int)+1) * 908673819652920949351 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G005082P00AtanRatio) = N3.frac (104807293997) 1099511627776 := root129_rdn_cert (104807293997 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (104807293997 : Int) * 1099511627776 = (104807293997 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G005082P00AtanRatio) = q11EdgeS005G005082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G005082P00AtanUp_exact : rup q11EdgeS005G005082P00AtanRatio = q11EdgeS005G005082P00AtanUp := by
  have hBridge1 : q11EdgeS005G005082P00AtanRatio = N3.frac (86616313787227932468) (908673819652920949351) := by simp only [q11EdgeS005G005082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (908673819652920949351 : Nat) := by decide +kernel
  have hInt3 : ((104807293998 : Int)-1) * 908673819652920949351 < (86616313787227932468 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (86616313787227932468 : Int) * 1099511627776 ≤ (104807293998 : Int) * 908673819652920949351 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G005082P00AtanRatio) = N3.frac (104807293998) 1099511627776 := root129_rup_cert (104807293998 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G005082P00AtanUp = N3.frac (52403646999) (549755813888) := by simp only [q11EdgeS005G005082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (104807293998 : Int) * 549755813888 = (52403646999 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G005082P00AtanRatio) = q11EdgeS005G005082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G005082P00AtanH0 : Rat := ((1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139 : Rat) / (495 * 2 ^ 400))
def q11EdgeS005G005082P00AtanH1 : Rat := ((350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109 : Rat) / (495 * 2 ^ 320))
def q11EdgeS005G005082P00AtanH2 : Rat := ((173790577918412478500965835581574638732154382766068658544299807629725993659 : Rat) / (495 * 2 ^ 240))
def q11EdgeS005G005082P00AtanH3 : Rat := ((143673739995589247111928332916272169166010279731759 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G005082P00AtanH4 : Rat := ((13199322895886158591643855 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G005082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G005082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G005082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G005082P00AtanP1 : Rat := ((10984568874973592236009 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G005082P00AtanP2 : Rat := ((120660753369038609820212928609749004356248081 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G005082P00AtanP3 : Rat := ((1325406355888406521406434451744547016853788898882291844790705348729 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G005082P00AtanP4 : Rat := ((14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G005082P00AtanP5 : Rat := ((159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G005082P00AtanP6 : Rat := ((1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G005082P00AtanH6_exact : hsum (-q11EdgeS005G005082P00AtanDown ^ 2) 6 0 = q11EdgeS005G005082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge8 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (-10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G005082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G005082P00AtanH5_exact : hsum (-q11EdgeS005G005082P00AtanDown ^ 2) 5 1 = q11EdgeS005G005082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge8 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (-10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G005082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10984568874973592236009 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH6)) = q11EdgeS005G005082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P00AtanDown ^ 2) 5 0 q11EdgeS005G005082P00AtanH6 q11EdgeS005G005082P00AtanH5 q11EdgeS005G005082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_35d7db31791746cf : q11EdgeS005G005082P00AtanH4 = N3.frac (13199322895886158591643855) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanH4_exact : hsum (-q11EdgeS005G005082P00AtanDown ^ 2) 4 2 = q11EdgeS005G005082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge8 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (-10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P00AtanH4 = N3.frac (13199322895886158591643855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35d7db31791746cf
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G005082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10984568874973592236009 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10984568874973592236009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH5) = N3.frac (-10984568874973592236009) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10984568874973592236009 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13199322895886158591643855 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH5)) = N3.frac (13199322895886158591643855) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13199322895886158591643855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13199322895886158591643855 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH5)) = q11EdgeS005G005082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P00AtanDown ^ 2) 4 1 q11EdgeS005G005082P00AtanH5 q11EdgeS005G005082P00AtanH4 q11EdgeS005G005082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_96d63838985d521f : q11EdgeS005G005082P00AtanH3 = N3.frac (143673739995589247111928332916272169166010279731759) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanH3_exact : hsum (-q11EdgeS005G005082P00AtanDown ^ 2) 3 3 = q11EdgeS005G005082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge8 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (-10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P00AtanH3 = N3.frac (143673739995589247111928332916272169166010279731759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96d63838985d521f
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P00AtanH4 = N3.frac (13199322895886158591643855) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_35d7db31791746cf
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10984568874973592236009 : Int) * (13199322895886158591643855 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-144988871452877398605209360377121397132434574695 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH4) = N3.frac (-144988871452877398605209360377121397132434574695) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-144988871452877398605209360377121397132434574695 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143673739995589247111928332916272169166010279731759 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH4)) = N3.frac (143673739995589247111928332916272169166010279731759) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143673739995589247111928332916272169166010279731759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143673739995589247111928332916272169166010279731759 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH4)) = q11EdgeS005G005082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P00AtanDown ^ 2) 3 2 q11EdgeS005G005082P00AtanH4 q11EdgeS005G005082P00AtanH3 q11EdgeS005G005082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b860f73416ddd8a6 : q11EdgeS005G005082P00AtanH2 = N3.frac (173790577918412478500965835581574638732154382766068658544299807629725993659) (((495 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanH2_exact : hsum (-q11EdgeS005G005082P00AtanDown ^ 2) 2 4 = q11EdgeS005G005082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge8 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (-10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P00AtanH2 = N3.frac (173790577918412478500965835581574638732154382766068658544299807629725993659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b860f73416ddd8a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P00AtanH3 = N3.frac (143673739995589247111928332916272169166010279731759) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_96d63838985d521f
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-10984568874973592236009 : Int) * (143673739995589247111928332916272169166010279731759 : Int) * (((99 * 2 ^ 240 : Nat) : Int) : Int) = (-225456298929514025556123398394858866953304604923523661947841259648672833 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH3) = N3.frac (-225456298929514025556123398394858866953304604923523661947841259648672833) (((99 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 240 : Nat) : Int) + (-225456298929514025556123398394858866953304604923523661947841259648672833 : Int) * 5) * (((495 * 2 ^ 240 : Nat) : Int) : Int) = (173790577918412478500965835581574638732154382766068658544299807629725993659 : Int) * 5 * ((99 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH3)) = N3.frac (173790577918412478500965835581574638732154382766068658544299807629725993659) (((495 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (173790577918412478500965835581574638732154382766068658544299807629725993659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) = (173790577918412478500965835581574638732154382766068658544299807629725993659 : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH3)) = q11EdgeS005G005082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P00AtanDown ^ 2) 2 3 q11EdgeS005G005082P00AtanH3 q11EdgeS005G005082P00AtanH2 q11EdgeS005G005082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_c6b072ac0dd46a4c : q11EdgeS005G005082P00AtanH1 = N3.frac (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109) (((495 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanH1_exact : hsum (-q11EdgeS005G005082P00AtanDown ^ 2) 1 5 = q11EdgeS005G005082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge8 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (-10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P00AtanH1 = N3.frac (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6b072ac0dd46a4c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P00AtanH2 = N3.frac (173790577918412478500965835581574638732154382766068658544299807629725993659) (((495 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b860f73416ddd8a6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10984568874973592236009 : Int) * (173790577918412478500965835581574638732154382766068658544299807629725993659 : Int) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (-1909014572966266580187787042182089432855000161339204372355655856660235839786866258468455165466931 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH2) = N3.frac (-1909014572966266580187787042182089432855000161339204372355655856660235839786866258468455165466931) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 320 : Nat) : Int) + (-1909014572966266580187787042182089432855000161339204372355655856660235839786866258468455165466931 : Int) * 3) * (((495 * 2 ^ 320 : Nat) : Int) : Int) = (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109 : Int) * 3 * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH2)) = N3.frac (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109) (((495 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) = (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109 : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH2)) = q11EdgeS005G005082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P00AtanDown ^ 2) 1 4 q11EdgeS005G005082P00AtanH2 q11EdgeS005G005082P00AtanH1 q11EdgeS005G005082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_b5115b3186602fc5 : q11EdgeS005G005082P00AtanH0 = N3.frac (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139) (((495 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanH0_exact : hsum (-q11EdgeS005G005082P00AtanDown ^ 2) 0 6 = q11EdgeS005G005082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge8 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (-10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G005082P00AtanH0 = N3.frac (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5115b3186602fc5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G005082P00AtanH1 = N3.frac (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109) (((495 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_c6b072ac0dd46a4c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((495 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt22 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt23 : (-10984568874973592236009 : Int) * (350528846353983897014990794475794009476591246027508502668906209434006018914018824495320289179068109 : Int) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (-3850408255440372064355519781815342491118464887446647853150450517610787613132744832078227940433787183745912673240213336981 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((495 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH1) = N3.frac (-3850408255440372064355519781815342491118464887446647853150450517610787613132744832078227940433787183745912673240213336981) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt27 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt28 : ((1 : Int) * ((495 * 2 ^ 400 : Nat) : Int) + (-3850408255440372064355519781815342491118464887446647853150450517610787613132744832078227940433787183745912673240213336981 : Int) * 1) * (((495 * 2 ^ 400 : Nat) : Int) : Int) = (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139 : Int) * 1 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH1)) = N3.frac (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139) (((495 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt31 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt32 : (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) = (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139 : Int) * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G005082P00AtanDown ^ 2)) * q11EdgeS005G005082P00AtanH1)) = q11EdgeS005G005082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G005082P00AtanDown ^ 2) 0 5 q11EdgeS005G005082P00AtanH1 q11EdgeS005G005082P00AtanH0 q11EdgeS005G005082P00AtanH1_exact hBridge33
theorem q11EdgeS005G005082P00AtanP0_exact : (q11EdgeS005G005082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G005082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G005082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G005082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_0ee330eedab838b3 : q11EdgeS005G005082P00AtanP1 = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanP1_exact : (q11EdgeS005G005082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G005082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G005082P00AtanP1 = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ee330eedab838b3
  have hBridge2 : q11EdgeS005G005082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G005082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge10 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10984568874973592236009 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P00AtanP0 * (q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10984568874973592236009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10984568874973592236009 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P00AtanP0 * (q11EdgeS005G005082P00AtanDown ^ 2)) = q11EdgeS005G005082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00AtanDown ^ 2) 0 q11EdgeS005G005082P00AtanP0 q11EdgeS005G005082P00AtanP1 q11EdgeS005G005082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_bc0c2c540c130450 : q11EdgeS005G005082P00AtanP2 = N3.frac (120660753369038609820212928609749004356248081) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanP2_exact : (q11EdgeS005G005082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G005082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G005082P00AtanP2 = N3.frac (120660753369038609820212928609749004356248081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0c2c540c130450
  have hBridge2 : q11EdgeS005G005082P00AtanP1 = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_0ee330eedab838b3
  have hBridge3 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge10 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10984568874973592236009 : Int) * (10984568874973592236009 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (120660753369038609820212928609749004356248081 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P00AtanP1 * (q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (120660753369038609820212928609749004356248081) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (120660753369038609820212928609749004356248081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (120660753369038609820212928609749004356248081 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P00AtanP1 * (q11EdgeS005G005082P00AtanDown ^ 2)) = q11EdgeS005G005082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00AtanDown ^ 2) 1 q11EdgeS005G005082P00AtanP1 q11EdgeS005G005082P00AtanP2 q11EdgeS005G005082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_f63f64b3373462a4 : q11EdgeS005G005082P00AtanP3 = N3.frac (1325406355888406521406434451744547016853788898882291844790705348729) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanP3_exact : (q11EdgeS005G005082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G005082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G005082P00AtanP3 = N3.frac (1325406355888406521406434451744547016853788898882291844790705348729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f63f64b3373462a4
  have hBridge2 : q11EdgeS005G005082P00AtanP2 = N3.frac (120660753369038609820212928609749004356248081) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_bc0c2c540c130450
  have hBridge3 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge10 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (120660753369038609820212928609749004356248081 : Int) * (10984568874973592236009 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1325406355888406521406434451744547016853788898882291844790705348729 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P00AtanP2 * (q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (1325406355888406521406434451744547016853788898882291844790705348729) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1325406355888406521406434451744547016853788898882291844790705348729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1325406355888406521406434451744547016853788898882291844790705348729 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P00AtanP2 * (q11EdgeS005G005082P00AtanDown ^ 2)) = q11EdgeS005G005082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00AtanDown ^ 2) 2 q11EdgeS005G005082P00AtanP2 q11EdgeS005G005082P00AtanP3 q11EdgeS005G005082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_115a56657d3e11d3 : q11EdgeS005G005082P00AtanP4 = N3.frac (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanP4_exact : (q11EdgeS005G005082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G005082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G005082P00AtanP4 = N3.frac (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115a56657d3e11d3
  have hBridge2 : q11EdgeS005G005082P00AtanP3 = N3.frac (1325406355888406521406434451744547016853788898882291844790705348729) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_f63f64b3373462a4
  have hBridge3 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge10 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1325406355888406521406434451744547016853788898882291844790705348729 : Int) * (10984568874973592236009 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P00AtanP3 * (q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P00AtanP3 * (q11EdgeS005G005082P00AtanDown ^ 2)) = q11EdgeS005G005082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00AtanDown ^ 2) 3 q11EdgeS005G005082P00AtanP3 q11EdgeS005G005082P00AtanP4 q11EdgeS005G005082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_5a5d587e5d18c45b : q11EdgeS005G005082P00AtanP5 = N3.frac (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanP5_exact : (q11EdgeS005G005082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G005082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G005082P00AtanP5 = N3.frac (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a5d587e5d18c45b
  have hBridge2 : q11EdgeS005G005082P00AtanP4 = N3.frac (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_115a56657d3e11d3
  have hBridge3 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge10 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (14559017403583962230149668710810474201915748488640667330358493536218177260235343216182561 : Int) * (10984568874973592236009 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P00AtanP4 * (q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P00AtanP4 * (q11EdgeS005G005082P00AtanDown ^ 2)) = q11EdgeS005G005082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00AtanDown ^ 2) 4 q11EdgeS005G005082P00AtanP4 q11EdgeS005G005082P00AtanP5 q11EdgeS005G005082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_aa1fa035bf534e20 : q11EdgeS005G005082P00AtanP6 = N3.frac (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanP6_exact : (q11EdgeS005G005082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G005082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G005082P00AtanP6 = N3.frac (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa1fa035bf534e20
  have hBridge2 : q11EdgeS005G005082P00AtanP5 = N3.frac (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_5a5d587e5d18c45b
  have hBridge3 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (104807293997 : Int) * (104807293997 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10984568874973592236009 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G005082P00AtanDown ^ 2) = (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanDown) := pow_two q11EdgeS005G005082P00AtanDown
  have hBridge10 : (q11EdgeS005G005082P00AtanDown ^ 2) = N3.frac (10984568874973592236009) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (159924529421607233866942930640203660466432275987595580250131113002566024015287177631648857945619043037142039049 : Int) * (10984568874973592236009 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G005082P00AtanP5 * (q11EdgeS005G005082P00AtanDown ^ 2)) = N3.frac (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G005082P00AtanP5 * (q11EdgeS005G005082P00AtanDown ^ 2)) = q11EdgeS005G005082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G005082P00AtanDown ^ 2) 5 q11EdgeS005G005082P00AtanP5 q11EdgeS005G005082P00AtanP6 q11EdgeS005G005082P00AtanP5_exact hBridge19
def q11EdgeS005G005082P00AtanSeries : QI := ⟨((2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789 : Rat) / (6435 * 2 ^ 520)), ((2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579 : Rat) / (6435 * 2 ^ 520))⟩
def q11EdgeS005G005082P00AtanShifted : QI := ⟨((1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G005082P00AtanPositive : QI := ⟨((1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Rat) / (613689422607421875 * 2 ^ 520)), ((1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Rat) / (613689422607421875 * 2 ^ 520))⟩
def q11EdgeS005G005082P00AtanValue : QI := ⟨((812028530887 : Rat) / 1099511627776), ((812028530889 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_bba1d2cbdb35964e : q11EdgeS005G005082P00AtanSeries.lo = N3.frac (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6e8df2c183e49112 : q11EdgeS005G005082P00AtanSeries.hi = N3.frac (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579) (((6435 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanSeries_exact : atser q11EdgeS005G005082P00AtanRatio = q11EdgeS005G005082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G005082P00AtanRatio q11EdgeS005G005082P00AtanDown q11EdgeS005G005082P00AtanUp q11EdgeS005G005082P00AtanH0 q11EdgeS005G005082P00AtanP6 q11EdgeS005G005082P00AtanSeries
    q11EdgeS005G005082P00AtanDown_exact q11EdgeS005G005082P00AtanUp_exact q11EdgeS005G005082P00AtanH0_exact q11EdgeS005G005082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P00AtanDown = N3.frac (104807293997) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G005082P00AtanUp = N3.frac (52403646999) (549755813888) := by simp only [q11EdgeS005G005082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G005082P00AtanH0 = N3.frac (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139) (((495 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_b5115b3186602fc5
  have hBridge7 : q11EdgeS005G005082P00AtanP6 = N3.frac (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_aa1fa035bf534e20
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (104807293997 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G005082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((495 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt14 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt15 : (104807293997 : Int) * (1274363281397579379815324470359675535302085902563018990998025930970009785285203646509596221933234439377026157453269795884139 : Int) * (((495 * 2 ^ 440 : Nat) : Int) : Int) = (133562567092417743104449639330934826161934069397271427209424400193803442956353183073747714113916961592913454011764060286189136722213583 : Int) * 1099511627776 * ((495 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanH0) = N3.frac (133562567092417743104449639330934826161934069397271427209424400193803442956353183073747714113916961592913454011764060286189136722213583) (((495 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (104807293997 : Int) * (1756702008229385324380329667743808381211627580306980456381089538030294379351848140659615317955758305380263318290759881060649501915441 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (184115183841617501106926423331006652686079702884107428203266085883521975309185794383410112133913793751063764481374458382856244535023239520907677 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanP6) = N3.frac (184115183841617501106926423331006652686079702884107428203266085883521975309185794383410112133913793751063764481374458382856244535023239520907677) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (184115183841617501106926423331006652686079702884107428203266085883521975309185794383410112133913793751063764481374458382856244535023239520907677 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (184115183841617501106926423331006652686079702884107428203266085883521975309185794383410112133913793751063764481374458382856244535023239520907677 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanP6) / (13 : Rat)) = N3.frac (184115183841617501106926423331006652686079702884107428203266085883521975309185794383410112133913793751063764481374458382856244535023239520907677) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt32 : ((133562567092417743104449639330934826161934069397271427209424400193803442956353183073747714113916961592913454011764060286189136722213583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (184115183841617501106926423331006652686079702884107428203266085883521975309185794383410112133913793751063764481374458382856244535023239520907677 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanH0) - ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanP6) / (13 : Rat))) = N3.frac (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((495 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 495 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 494)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt37 : ((133562567092417743104449639330934826161934069397271427209424400193803442956353183073747714113916961592913454011764060286189136722213583 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (184115183841617501106926423331006652686079702884107428203266085883521975309185794383410112133913793751063764481374458382856244535023239520907677 : Int) * ((495 * 2 ^ 440 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2099074066596546386048283297026047392488529651031138832516643632127192724064759392507138748141745827464317300179855987288095940305740607740730360706175284752019 : Int) * ((495 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanH0) + ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanP6) / (13 : Rat))) = N3.frac (2099074066596546386048283297026047392488529651031138832516643632127192724064759392507138748141745827464317300179855987288095940305740607740730360706175284752019) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((52403646999 : Int) * 1099511627776 - (104807293997 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G005082P00AtanUp - q11EdgeS005G005082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt47 : ((2099074066596546386048283297026047392488529651031138832516643632127192724064759392507138748141745827464317300179855987288095940305740607740730360706175284752019 : Int) * 1099511627776 + (1 : Int) * ((6435 * 2 ^ 520 : Nat) : Int)) * (((6435 * 2 ^ 520 : Nat) : Int) : Int) = (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanH0) + ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P00AtanUp - q11EdgeS005G005082P00AtanDown)) = N3.frac (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579) (((6435 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G005082P00AtanSeries.lo = N3.frac (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bba1d2cbdb35964e
  have hBridge52 : q11EdgeS005G005082P00AtanSeries.hi = N3.frac (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e8df2c183e49112
  have hInt53 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt54 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt55 : (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanH0) - ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanP6) / (13 : Rat))) = q11EdgeS005G005082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt58 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt59 : (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) = (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanH0) + ((q11EdgeS005G005082P00AtanDown * q11EdgeS005G005082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G005082P00AtanUp - q11EdgeS005G005082P00AtanDown)) = q11EdgeS005G005082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_e1920129331e91fd : q11EdgeS005G005082P00AtanShifted.lo = N3.frac (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0f1df36b9b96c2ec : q11EdgeS005G005082P00AtanShifted.hi = N3.frac (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanShifted_exact : atanS q11EdgeS005G005082P00AtanReduced = q11EdgeS005G005082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G005082P00AtanReduced q11EdgeS005G005082P00AtanRatio q11EdgeS005G005082P00AtanIndex q11EdgeS005G005082P00AtanSeries q11EdgeS005G005082P00AtanShifted
    q11EdgeS005G005082P00AtanIndex_exact q11EdgeS005G005082P00AtanRatio_exact q11EdgeS005G005082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G005082P00AtanSeries.lo = N3.frac (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_bba1d2cbdb35964e
  have hBridge9 : q11EdgeS005G005082P00AtanSeries.hi = N3.frac (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579) (((6435 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_6e8df2c183e49112
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt12 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt13 : ((643501108793284386802 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2099074066596364112016280095699951535329431954444979613610788365773271490639734705751582654205306251453304725524042434161259379591941580058640687699049586151789 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G005082P00AtanSeries.lo) = N3.frac (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((6435 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 6435 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 6434)
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : ((643501108793284386803 : Int) * ((6435 * 2 ^ 520 : Nat) : Int) + (2099074066616634837969566707034987970662248676208631061564692721482971399099948659646443939907219997237530871014269473589862191924072815464226580822121262034579 : Int) * 1000000000000000000000) * (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) = (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Int) * 1000000000000000000000 * ((6435 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G005082P00AtanSeries.hi) = N3.frac (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G005082P00AtanShifted.lo = N3.frac (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1920129331e91fd
  have hBridge21 : q11EdgeS005G005082P00AtanShifted.hi = N3.frac (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f1df36b9b96c2ec
  have hInt22 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt23 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt24 : (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G005082P00AtanSeries.lo) = q11EdgeS005G005082P00AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt27 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt28 : (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G005082P00AtanSeries.hi) = q11EdgeS005G005082P00AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G005082P00AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_85474060d4cdd071 : q11EdgeS005G005082P00AtanPositive.lo = N3.frac (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d2fd9ff8aa891a4a : q11EdgeS005G005082P00AtanPositive.hi = N3.frac (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G005082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G005082P00AtanPositive_exact : atanP q11EdgeS005G005082P00AtanMagnitude = q11EdgeS005G005082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G005082P00AtanMagnitude q11EdgeS005G005082P00AtanReduced q11EdgeS005G005082P00AtanShifted q11EdgeS005G005082P00AtanPositive
    q11EdgeS005G005082P00AtanReduced_exact q11EdgeS005G005082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P00AtanMagnitude = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (122899468564306983117 : Int) * 1 ≤ (1 : Int) * 134993853490000000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G005082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P00AtanShifted.lo = N3.frac (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e1920129331e91fd
  have hBridge10 : q11EdgeS005G005082P00AtanShifted.hi = N3.frac (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0f1df36b9b96c2ec
  have hBridge11 : q11EdgeS005G005082P00AtanPositive.lo = N3.frac (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85474060d4cdd071
  have hBridge12 : q11EdgeS005G005082P00AtanPositive.hi = N3.frac (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2fd9ff8aa891a4a
  have hInt13 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt14 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt15 : (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G005082P00AtanShifted.lo = q11EdgeS005G005082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt18 : (((613689422607421875 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt19 : (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) = (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G005082P00AtanShifted.hi = q11EdgeS005G005082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G005082P00AtanValue_exact : atanI q11EdgeS005G005082P00AtanArgument = q11EdgeS005G005082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G005082P00AtanArgument q11EdgeS005G005082P00AtanMagnitude q11EdgeS005G005082P00AtanPositive q11EdgeS005G005082P00AtanValue
    q11EdgeS005G005082P00AtanMagnitude_exact q11EdgeS005G005082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P00AtanArgument = N3.frac (122899468564306983117) (134993853490000000000) := by simp only [q11EdgeS005G005082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (134993853490000000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 134993853490000000000 ≤ (122899468564306983117 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G005082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G005082P00AtanPositive.lo = N3.frac (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_85474060d4cdd071
  have hBridge10 : q11EdgeS005G005082P00AtanPositive.hi = N3.frac (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043) (((613689422607421875 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d2fd9ff8aa891a4a
  have hInt11 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt12 : (812028530887 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) ≤ (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1072695258563337950133147368806698681293389316530273104892892436652384914640960174001147493706957144906498126415035327581259679573766186086224358165951622307397055721622208512 rfl
  have hInt13 : (1555671320099270822172156848792653251903718410963343765920785742169623099526087549582108459892235245080922570439570688548938076681707415643772745976785545242277127812765135837 : Int) * 1099511627776 < ((812028530887 : Int)+1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1033731597617829343220340201101861373158019840098439087139605558717477183345447902066236810704762180220097454821049578113171625013511064343592549337811833692602944278377791487 rfl
  have hBridge14 : (rdn q11EdgeS005G005082P00AtanPositive.lo) = N3.frac (812028530887) 1099511627776 := root129_rdn_cert (812028530887 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((613689422607421875 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 613689422607421875 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 613689422607421874)
  have hInt16 : ((812028530889 : Int)-1) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) < (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1091808078417557654935213818323366534602981689819002358627650245360522477360932836080435934879551438342216368028391961078649161460679897763576477189330453922506442074245562367 rfl
  have hInt17 : (1555671320101203989245919179592376559712667975666779266125870424995466051645432321928108251122865710028807175955437470685782927528382651875225719640064197832481076495171243043 : Int) * 1099511627776 ≤ (812028530889 : Int) * ((613689422607421875 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1014618777763609638418273751585193519848427466809709833404847750009339620625475239986948369532167886784379213207692944615782143126597352666240430314433002077493557925754437632 rfl
  have hBridge18 : (rup q11EdgeS005G005082P00AtanPositive.hi) = N3.frac (812028530889) 1099511627776 := root129_rup_cert (812028530889 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G005082P00AtanValue.lo = N3.frac (812028530887) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G005082P00AtanValue.hi = N3.frac (812028530889) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (812028530887 : Int) * 1099511627776 = (812028530887 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G005082P00AtanPositive.lo) = q11EdgeS005G005082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (812028530889 : Int) * 1099511627776 = (812028530889 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G005082P00AtanPositive.hi) = q11EdgeS005G005082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G005082P00 : EV := ⟨⟨((274043970121 : Rat) / 1099511627776), ((274043970125 : Rat) / 1099511627776)⟩, ⟨((944914534105 : Rat) / 2199023255552), ((944914534107 : Rat) / 2199023255552)⟩, ⟨((812028530887 : Rat) / 1099511627776), ((812028530889 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G005082P00AtU_exact : edge q11EdgeS005G005082P00U q11EdgeS005G005082Y = q11EdgeS005G005082P00 := by
  refine q11Edge082_exact q11EdgeS005G005082P00U q11EdgeS005G005082Y q11EdgeS005G005082P00LogArgument q11EdgeS005G005082P00AtanArgument q11EdgeS005G005082P00LogValue q11EdgeS005G005082P00AtanValue q11EdgeS005G005082P00
    q11EdgeS005G005082P00LogArgument_exact q11EdgeS005G005082P00AtanArgument_exact q11EdgeS005G005082P00LogValue_exact q11EdgeS005G005082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G005082P00U = N3.frac (368698405692920949351) (356375797868763245000) := by simp only [q11EdgeS005G005082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 356375797868763245000 ≤ (368698405692920949351 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G005082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (71275159573752649 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 71275159573752649 ≤ (80996312094000000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G005082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G005082P00LogValue.lo = N3.frac (944914534105) (1099511627776) := by simp only [q11EdgeS005G005082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G005082P00LogValue.hi = N3.frac (944914534107) (1099511627776) := by simp only [q11EdgeS005G005082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (944914534105 : Int) * (2199023255552 : Int) = (944914534105 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.lo) = N3.frac (944914534105) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (944914534107 : Int) * (2199023255552 : Int) = (944914534107 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.hi) = N3.frac (944914534107) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G005082P00AtanValue.lo = N3.frac (812028530887) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G005082P00AtanValue.hi = N3.frac (812028530889) (1099511627776) := by simp only [q11EdgeS005G005082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((944914534105 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1254108721447 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.lo) - (1 : Rat)) = N3.frac (-1254108721447) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (368698405692920949351 : Int) * (-1254108721447 : Int) * (783678667229309254267819786240000 : Int) = (-462387886163096397889424054430897 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.lo) - (1 : Rat))) = N3.frac (-462387886163096397889424054430897) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (16547269156024266348560384 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (80996312094000000 : Int) * (812028530887 : Int) * (16547269156024266348560384 : Int) = (13887524560168025896828125 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.lo) = N3.frac (13887524560168025896828125) (16547269156024266348560384) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (16547269156024266348560384 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (783678667229309254267819786240000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-462387886163096397889424054430897 : Int) * 16547269156024266348560384 + (13887524560168025896828125 : Int) * 783678667229309254267819786240000) * (783678667229309254267819786240000 : Int) = (195325277006461308584355945569103 : Int) * 783678667229309254267819786240000 * 16547269156024266348560384 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.lo)) = N3.frac (195325277006461308584355945569103) (783678667229309254267819786240000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((944914534107 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1254108721445 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.hi) - (1 : Rat)) = N3.frac (-1254108721445) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (356375797868763245000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (368698405692920949351 : Int) * (-1254108721445 : Int) * (156735733445861850853563957248000 : Int) = (-92477577232471800215607642506439 : Int) * 356375797868763245000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.hi) - (1 : Rat))) = N3.frac (-92477577232471800215607642506439) (156735733445861850853563957248000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (71275159573752649 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (80996312094000000 : Int) * (812028530889 : Int) * (612248958772897854896734208 : Int) = (513838408727482525559109375 : Int) * 71275159573752649 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.hi) = N3.frac (513838408727482525559109375) (612248958772897854896734208) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (612248958772897854896734208 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (156735733445861850853563957248000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-92477577232471800215607642506439 : Int) * 612248958772897854896734208 + (513838408727482525559109375 : Int) * 156735733445861850853563957248000) * (156735733445861850853563957248000 : Int) = (39065055401763726327524357493561 : Int) * 156735733445861850853563957248000 * 612248958772897854896734208 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.hi)) = N3.frac (39065055401763726327524357493561) (156735733445861850853563957248000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (783678667229309254267819786240000 : Nat) := by decide +kernel
  have hInt79 : (274043970121 : Int) * 783678667229309254267819786240000 ≤ (195325277006461308584355945569103 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (195325277006461308584355945569103 : Int) * 1099511627776 < ((274043970121 : Int)+1) * 783678667229309254267819786240000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.lo))) = N3.frac (274043970121) 1099511627776 := root129_rdn_cert (274043970121 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (156735733445861850853563957248000 : Nat) := by decide +kernel
  have hInt83 : ((274043970125 : Int)-1) * 156735733445861850853563957248000 < (39065055401763726327524357493561 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (39065055401763726327524357493561 : Int) * 1099511627776 ≤ (274043970125 : Int) * 156735733445861850853563957248000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.hi))) = N3.frac (274043970125) 1099511627776 := root129_rup_cert (274043970125 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G005082P00.g.lo = N3.frac (274043970121) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (274043970121 : Int) * 1099511627776 = (274043970121 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.lo))) = q11EdgeS005G005082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G005082P00.g.hi = N3.frac (274043970125) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (274043970125 : Int) * 1099511627776 = (274043970125 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G005082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G005082Y * q11EdgeS005G005082P00AtanValue.hi))) = q11EdgeS005G005082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G005082P00.l.lo = N3.frac (944914534105) (2199023255552) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (944914534105 : Int) * 2199023255552 = (944914534105 : Int) * 2199023255552 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.lo) = q11EdgeS005G005082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G005082P00.l.hi = N3.frac (944914534107) (2199023255552) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (944914534107 : Int) * 2199023255552 = (944914534107 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G005082P00LogValue.hi) = q11EdgeS005G005082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G005082P00.a.lo = N3.frac (812028530887) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (812028530887 : Int) * 1099511627776 = (812028530887 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G005082P00AtanValue.lo = q11EdgeS005G005082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G005082P00.a.hi = N3.frac (812028530889) (1099511627776) := by simp only [q11EdgeS005G005082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (812028530889 : Int) * 1099511627776 = (812028530889 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G005082P00AtanValue.hi = q11EdgeS005G005082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G005082P00_exact : edge (q11EdgeS005G005082X - pinnedEdge 0) q11EdgeS005G005082Y = q11EdgeS005G005082P00 := by
  rw [q11EdgeS005G005082P00U_exact]
  exact q11EdgeS005G005082P00AtU_exact

end Li2Lean.P0.Q11Data
end
