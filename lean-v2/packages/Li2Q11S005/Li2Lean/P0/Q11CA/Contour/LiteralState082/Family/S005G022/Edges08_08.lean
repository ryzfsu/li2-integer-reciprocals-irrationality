/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G022.Coordinates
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

def q11EdgeS005G022082P08U : Rat := ((-1724293401322225246769 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082P08LogArgument : Rat := ((5414234919819898989090251902393342944939361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082P08AtanArgument : Rat := ((-1724293401322225246769 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082P08U_exact : q11EdgeS005G022082X - pinnedEdge 8 = q11EdgeS005G022082P08U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 8 = N3.frac (40) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (40 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (-1724293401322225246769 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 8) = N3.frac (-1724293401322225246769) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P08U = N3.frac (-1724293401322225246769) (1802050350894318845000) := by simp only [q11EdgeS005G022082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1724293401322225246769 : Int) * 1802050350894318845000 = (-1724293401322225246769 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 8) = q11EdgeS005G022082P08U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P08LogArgument_exact : q11EdgeS005G022082P08U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P08LogArgument := by
  have hBridge1 : q11EdgeS005G022082P08U = N3.frac (-1724293401322225246769) (1802050350894318845000) := by simp only [q11EdgeS005G022082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1724293401322225246769 : Int) * (-1724293401322225246769 : Int) * (3247385467158337676087497696522134025000000 : Int) = (2973187733843368534382595652393342944939361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08U * q11EdgeS005G022082P08U) = N3.frac (2973187733843368534382595652393342944939361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08U ^ 2) = (q11EdgeS005G022082P08U * q11EdgeS005G022082P08U) := pow_two q11EdgeS005G022082P08U
  have hBridge8 : (q11EdgeS005G022082P08U ^ 2) = N3.frac (2973187733843368534382595652393342944939361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (312477019057500000 : Int) * (312477019057500000 : Int) * (129895418686333507043499907860885361 : Int) = (97641887439061218188306250000000000 : Int) * 360410070178863769 * 360410070178863769 := by decide +kernel
  have hBridge14 : (q11EdgeS005G022082Y * q11EdgeS005G022082Y) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G022082Y ^ 2) = (q11EdgeS005G022082Y * q11EdgeS005G022082Y) := pow_two q11EdgeS005G022082Y
  have hBridge16 : (q11EdgeS005G022082Y ^ 2) = N3.frac (97641887439061218188306250000000000) (129895418686333507043499907860885361) := hBridge15.trans hBridge14
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (129895418686333507043499907860885361 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((2973187733843368534382595652393342944939361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (5414234919819898989090251902393342944939361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P08U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (5414234919819898989090251902393342944939361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P08LogArgument = N3.frac (5414234919819898989090251902393342944939361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5414234919819898989090251902393342944939361 : Int) * 3247385467158337676087497696522134025000000 = (5414234919819898989090251902393342944939361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P08U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P08LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P08AtanArgument_exact : q11EdgeS005G022082P08U / q11EdgeS005G022082Y = q11EdgeS005G022082P08AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P08U = N3.frac (-1724293401322225246769) (1802050350894318845000) := by simp only [q11EdgeS005G022082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1724293401322225246769 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (-1724293401322225246769 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P08U / q11EdgeS005G022082Y) = N3.frac (-1724293401322225246769) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P08AtanArgument = N3.frac (-1724293401322225246769) (1562385095287500000000) := by simp only [q11EdgeS005G022082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1724293401322225246769 : Int) * 1562385095287500000000 = (-1724293401322225246769 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P08U / q11EdgeS005G022082Y) = q11EdgeS005G022082P08AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P08LogK : Int := 1
def q11EdgeS005G022082P08LogDown : Rat := ((458292856673 : Rat) / 549755813888)
def q11EdgeS005G022082P08LogUp : Rat := ((916585713347 : Rat) / 1099511627776)
def q11EdgeS005G022082P08LogY : Rat := ((-91462957215 : Rat) / 1008048670561)
theorem q11EdgeS005G022082P08LogK_exact : logRed q11EdgeS005G022082P08LogArgument = q11EdgeS005G022082P08LogK := by
  have hBridge1 : q11EdgeS005G022082P08LogArgument = N3.frac (5414234919819898989090251902393342944939361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-1454055219501131072430406373895253112025759 : Int) * 5414234919819898989090251902393342944939361 + (2424287669076261201734907633337669769855605 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P08LogArgument.num = (5414234919819898989090251902393342944939361 : Int) ∧ q11EdgeS005G022082P08LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (-1454055219501131072430406373895253112025759) (2424287669076261201734907633337669769855605) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 141 ≤ 5414234919819898989090251902393342944939361 := by decide +kernel
  have hInt6 : (5414234919819898989090251902393342944939361 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 5414234919819898989090251902393342944939361 = 141 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5414234919819898989090251902393342944939361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (5414234919819898989090251902393342944939361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P08LogArgument / pow2z (0 : Int)) = N3.frac (5414234919819898989090251902393342944939361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (3 : Int) := by decide +kernel
  have hInt40 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt41 : (4 : Int) * 3247385467158337676087497696522134025000000 < (5414234919819898989090251902393342944939361 : Int) * 3 := by decide +kernel
  have hBridge42 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082P08LogArgument / pow2z (0 : Int)) := by simpa only [hBridge30, hBridge22] using N3.lt hInt39 hInt40 hInt41
  have hInt43 : (141 : Int) - 141 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P08LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P08LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 5414234919819898989090251902393342944939361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt43
  exact root129_logRed_upper q11EdgeS005G022082P08LogArgument (0) he hBridge42
theorem q11EdgeS005G022082P08LogDown_exact : rdn (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK) = q11EdgeS005G022082P08LogDown := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogArgument = N3.frac (5414234919819898989090251902393342944939361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6494770934316675352174995393044268050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5414234919819898989090251902393342944939361 : Int) * 1 * (6494770934316675352174995393044268050000000 : Int) = (5414234919819898989090251902393342944939361 : Int) * 3247385467158337676087497696522134025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK) = N3.frac (5414234919819898989090251902393342944939361) (6494770934316675352174995393044268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6494770934316675352174995393044268050000000 : Nat) := by decide +kernel
  have hInt17 : (916585713346 : Int) * 6494770934316675352174995393044268050000000 ≤ (5414234919819898989090251902393342944939361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5414234919819898989090251902393342944939361 : Int) * 1099511627776 < ((916585713346 : Int)+1) * 6494770934316675352174995393044268050000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK)) = N3.frac (916585713346) 1099511627776 := root129_rdn_cert (916585713346 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P08LogDown = N3.frac (458292856673) (549755813888) := by simp only [q11EdgeS005G022082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916585713346 : Int) * 549755813888 = (458292856673 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK)) = q11EdgeS005G022082P08LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P08LogUp_exact : rup (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK) = q11EdgeS005G022082P08LogUp := by
  have hBridge1 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt2 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge4 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (1 : Int) = (2 : Rat) := hBridge4
  have hBridge6 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P08LogK = pow2z (1 : Int) := by simp only [q11EdgeS005G022082P08LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P08LogK = N3.frac (2) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogArgument = N3.frac (5414234919819898989090251902393342944939361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6494770934316675352174995393044268050000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5414234919819898989090251902393342944939361 : Int) * 1 * (6494770934316675352174995393044268050000000 : Int) = (5414234919819898989090251902393342944939361 : Int) * 3247385467158337676087497696522134025000000 * (2 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK) = N3.frac (5414234919819898989090251902393342944939361) (6494770934316675352174995393044268050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (6494770934316675352174995393044268050000000 : Nat) := by decide +kernel
  have hInt17 : ((916585713347 : Int)-1) * 6494770934316675352174995393044268050000000 < (5414234919819898989090251902393342944939361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (5414234919819898989090251902393342944939361 : Int) * 1099511627776 ≤ (916585713347 : Int) * 6494770934316675352174995393044268050000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK)) = N3.frac (916585713347) 1099511627776 := root129_rup_cert (916585713347 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P08LogUp = N3.frac (916585713347) (1099511627776) := by simp only [q11EdgeS005G022082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (916585713347 : Int) * 1099511627776 = (916585713347 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P08LogArgument / pow2z q11EdgeS005G022082P08LogK)) = q11EdgeS005G022082P08LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P08LogY_exact : logCoordinate q11EdgeS005G022082P08LogDown = q11EdgeS005G022082P08LogY := by
  have hBridge1 : q11EdgeS005G022082P08LogDown = N3.frac (458292856673) (549755813888) := by simp only [q11EdgeS005G022082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((458292856673 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-91462957215 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P08LogDown - (1 : Rat)) = N3.frac (-91462957215) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((458292856673 : Int) * 1 + (1 : Int) * 549755813888) * (549755813888 : Int) = (1008048670561 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P08LogDown + (1 : Rat)) = N3.frac (1008048670561) (549755813888) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-91462957215 : Int) * 549755813888 * (1008048670561 : Int) = (-91462957215 : Int) * 549755813888 * (1008048670561 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P08LogDown - (1 : Rat)) / (q11EdgeS005G022082P08LogDown + (1 : Rat))) = N3.frac (-91462957215) (1008048670561) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P08LogDown = ((q11EdgeS005G022082P08LogDown - (1 : Rat)) / (q11EdgeS005G022082P08LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P08LogDown = N3.frac (-91462957215) (1008048670561) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-91462957215 : Int) * 1008048670561 = (-91462957215 : Int) * 1008048670561 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P08LogDown = q11EdgeS005G022082P08LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P08LogH0 : Rat := ((11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436 : Rat) / 11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611)
def q11EdgeS005G022082P08LogH1 : Rat := ((11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651 : Rat) / 35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273)
def q11EdgeS005G022082P08LogH2 : Rat := ((11610324555822616154215830225598074195123791452491630623317118360380328096 : Rat) / 57710082706049464807652778190888178511470702678092625249467914141957604855)
def q11EdgeS005G022082P08LogH3 : Rat := ((11431657921512419617204733002554589788304916186551 : Rat) / 79509080314836999987713983483670644855329839863757)
def q11EdgeS005G022082P08LogH4 : Rat := ((11253072597300410873607956 : Rat) / 100600050099760151297417379)
def q11EdgeS005G022082P08LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P08LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P08LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P08LogP1 : Rat := ((8365472542512920556225 : Rat) / 1016162122219799508054721)
def q11EdgeS005G022082P08LogP2 : Rat := ((69981130859537587422918296844898163386250625 : Rat) / 1032585458634246753087194590697021361757530387841)
def q11EdgeS005G022082P08LogP3 : Rat := ((585425228699465306969076085452658635724324172285395350092253890625 : Rat) / 1049274231019081178320959603470694154754012775965320459081234802581047361)
def q11EdgeS005G022082P08LogP4 : Rat := ((4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625 : Rat) / 1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281)
def q11EdgeS005G022082P08LogP5 : Rat := ((40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625 : Rat) / 1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601)
def q11EdgeS005G022082P08LogP6 : Rat := ((342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625 : Rat) / 1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321)
theorem q11EdgeS005G022082P08LogH6_exact : hsum (q11EdgeS005G022082P08LogY ^ 2) 6 0 = q11EdgeS005G022082P08LogH6 := by
  have hBridge1 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge8 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P08LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P08LogH5_exact : hsum (q11EdgeS005G022082P08LogY ^ 2) 5 1 = q11EdgeS005G022082P08LogH5 := by
  have hBridge1 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge8 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P08LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P08LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8365472542512920556225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 1016162122219799508054721 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH6)) = q11EdgeS005G022082P08LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 5 0 q11EdgeS005G022082P08LogH6 q11EdgeS005G022082P08LogH5 q11EdgeS005G022082P08LogH6_exact hBridge32
theorem q11EdgeS005G022082P08LogH4_exact : hsum (q11EdgeS005G022082P08LogY ^ 2) 4 2 = q11EdgeS005G022082P08LogH4 := by
  have hBridge1 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge8 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogH4 = N3.frac (11253072597300410873607956) (100600050099760151297417379) := by simp only [q11EdgeS005G022082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P08LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P08LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11177783344417794588601931 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8365472542512920556225 : Int) * (1 : Int) * (11177783344417794588601931 : Int) = (8365472542512920556225 : Int) * 1016162122219799508054721 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH5) = N3.frac (8365472542512920556225) (11177783344417794588601931) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11177783344417794588601931 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100600050099760151297417379 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11177783344417794588601931 + (8365472542512920556225 : Int) * 9) * (100600050099760151297417379 : Int) = (11253072597300410873607956 : Int) * 9 * 11177783344417794588601931 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH5)) = N3.frac (11253072597300410873607956) (100600050099760151297417379) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (100600050099760151297417379 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (100600050099760151297417379 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11253072597300410873607956 : Int) * 100600050099760151297417379 = (11253072597300410873607956 : Int) * 100600050099760151297417379 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH5)) = q11EdgeS005G022082P08LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 4 1 q11EdgeS005G022082P08LogH5 q11EdgeS005G022082P08LogH4 q11EdgeS005G022082P08LogH5_exact hBridge32
theorem q11EdgeS005G022082P08LogH3_exact : hsum (q11EdgeS005G022082P08LogY ^ 2) 3 3 = q11EdgeS005G022082P08LogH3 := by
  have hBridge1 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge8 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogH3 = N3.frac (11431657921512419617204733002554589788304916186551) (79509080314836999987713983483670644855329839863757) := by simp only [q11EdgeS005G022082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P08LogH4 = N3.frac (11253072597300410873607956) (100600050099760151297417379) := by simp only [q11EdgeS005G022082P08LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (100600050099760151297417379 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11358440044976714283959140497667234979332834266251 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8365472542512920556225 : Int) * (11253072597300410873607956 : Int) * (11358440044976714283959140497667234979332834266251 : Int) = (10459696647957904749370357841050686996011702900 : Int) * 1016162122219799508054721 * 100600050099760151297417379 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH4) = N3.frac (10459696647957904749370357841050686996011702900) (11358440044976714283959140497667234979332834266251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11358440044976714283959140497667234979332834266251 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (79509080314836999987713983483670644855329839863757 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11358440044976714283959140497667234979332834266251 + (10459696647957904749370357841050686996011702900 : Int) * 7) * (79509080314836999987713983483670644855329839863757 : Int) = (11431657921512419617204733002554589788304916186551 : Int) * 7 * 11358440044976714283959140497667234979332834266251 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH4)) = N3.frac (11431657921512419617204733002554589788304916186551) (79509080314836999987713983483670644855329839863757) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (79509080314836999987713983483670644855329839863757 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (79509080314836999987713983483670644855329839863757 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11431657921512419617204733002554589788304916186551 : Int) * 79509080314836999987713983483670644855329839863757 = (11431657921512419617204733002554589788304916186551 : Int) * 79509080314836999987713983483670644855329839863757 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH4)) = q11EdgeS005G022082P08LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 3 2 q11EdgeS005G022082P08LogH4 q11EdgeS005G022082P08LogH3 q11EdgeS005G022082P08LogH4_exact hBridge32
theorem q11EdgeS005G022082P08LogH2_exact : hsum (q11EdgeS005G022082P08LogY ^ 2) 2 4 = q11EdgeS005G022082P08LogH2 := by
  have hBridge1 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge8 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogH2 = N3.frac (11610324555822616154215830225598074195123791452491630623317118360380328096) (57710082706049464807652778190888178511470702678092625249467914141957604855) := by simp only [q11EdgeS005G022082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P08LogH3 = N3.frac (11431657921512419617204733002554589788304916186551) (79509080314836999987713983483670644855329839863757) := by simp only [q11EdgeS005G022082P08LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (79509080314836999987713983483670644855329839863757 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11542016541209892961530555638177635702294140535618525049893582828391520971 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8365472542512920556225 : Int) * (11431657921512419617204733002554589788304916186551 : Int) * (11542016541209892961530555638177635702294140535618525049893582828391520971 : Int) = (13661602922544638537054917484087698565930183374621114684707106397761425 : Int) * 1016162122219799508054721 * 79509080314836999987713983483670644855329839863757 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH3) = N3.frac (13661602922544638537054917484087698565930183374621114684707106397761425) (11542016541209892961530555638177635702294140535618525049893582828391520971) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11542016541209892961530555638177635702294140535618525049893582828391520971 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (57710082706049464807652778190888178511470702678092625249467914141957604855 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11542016541209892961530555638177635702294140535618525049893582828391520971 + (13661602922544638537054917484087698565930183374621114684707106397761425 : Int) * 5) * (57710082706049464807652778190888178511470702678092625249467914141957604855 : Int) = (11610324555822616154215830225598074195123791452491630623317118360380328096 : Int) * 5 * 11542016541209892961530555638177635702294140535618525049893582828391520971 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH3)) = N3.frac (11610324555822616154215830225598074195123791452491630623317118360380328096) (57710082706049464807652778190888178511470702678092625249467914141957604855) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (57710082706049464807652778190888178511470702678092625249467914141957604855 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (57710082706049464807652778190888178511470702678092625249467914141957604855 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11610324555822616154215830225598074195123791452491630623317118360380328096 : Int) * 57710082706049464807652778190888178511470702678092625249467914141957604855 = (11610324555822616154215830225598074195123791452491630623317118360380328096 : Int) * 57710082706049464807652778190888178511470702678092625249467914141957604855 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH3)) = q11EdgeS005G022082P08LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 2 3 q11EdgeS005G022082P08LogH3 q11EdgeS005G022082P08LogH2 q11EdgeS005G022082P08LogH3_exact hBridge32
theorem q11EdgeS005G022082P08LogH1_exact : hsum (q11EdgeS005G022082P08LogY ^ 2) 1 5 = q11EdgeS005G022082P08LogH1 := by
  have hBridge1 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge8 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogH1 = N3.frac (11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651) (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273) := by simp only [q11EdgeS005G022082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P08LogH2 = N3.frac (11610324555822616154215830225598074195123791452491630623317118360380328096) (57710082706049464807652778190888178511470702678092625249467914141957604855) := by simp only [q11EdgeS005G022082P08LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (57710082706049464807652778190888178511470702678092625249467914141957604855 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11728560023211874836899140669958276117172157993884541961487064946982956063991791948749894687054091 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8365472542512920556225 : Int) * (11610324555822616154215830225598074195123791452491630623317118360380328096 : Int) * (11728560023211874836899140669958276117172157993884541961487064946982956063991791948749894687054091 : Int) = (19425170256279523157964695526845881845080151827240949551741721288758951033601915584309663039520 : Int) * 1016162122219799508054721 * 57710082706049464807652778190888178511470702678092625249467914141957604855 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH2) = N3.frac (19425170256279523157964695526845881845080151827240949551741721288758951033601915584309663039520) (11728560023211874836899140669958276117172157993884541961487064946982956063991791948749894687054091) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11728560023211874836899140669958276117172157993884541961487064946982956063991791948749894687054091 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11728560023211874836899140669958276117172157993884541961487064946982956063991791948749894687054091 + (19425170256279523157964695526845881845080151827240949551741721288758951033601915584309663039520 : Int) * 3) * (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 : Int) = (11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651 : Int) * 3 * 11728560023211874836899140669958276117172157993884541961487064946982956063991791948749894687054091 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH2)) = N3.frac (11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651) (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651 : Int) * 35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 = (11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651 : Int) * 35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH2)) = q11EdgeS005G022082P08LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 1 4 q11EdgeS005G022082P08LogH2 q11EdgeS005G022082P08LogH1 q11EdgeS005G022082P08LogH2_exact hBridge32
theorem q11EdgeS005G022082P08LogH0_exact : hsum (q11EdgeS005G022082P08LogY ^ 2) 0 6 = q11EdgeS005G022082P08LogH0 := by
  have hBridge1 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge8 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P08LogH0 = N3.frac (11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436) (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611) := by simp only [q11EdgeS005G022082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P08LogH1 = N3.frac (11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651) (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273) := by simp only [q11EdgeS005G022082P08LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (8365472542512920556225 : Int) * (11786835533980713406373034756538813762707398449366264810142290110849232917092597695502823676172651 : Int) * (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) = (32867483007543758732268964157952090978781863706465476514972606026825407244917597982710354288765757697629805810017600825 : Int) * 1016162122219799508054721 * 35185680069635624510697422009874828351516473981653625884461194840948868191975375846249684061162273 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH1) = N3.frac (32867483007543758732268964157952090978781863706465476514972606026825407244917597982710354288765757697629805810017600825) (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 + (32867483007543758732268964157952090978781863706465476514972606026825407244917597982710354288765757697629805810017600825 : Int) * 1) * (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) = (11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436 : Int) * 1 * 11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH1)) = N3.frac (11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436) (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436 : Int) * 11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 = (11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436 : Int) * 11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P08LogY ^ 2) * q11EdgeS005G022082P08LogH1)) = q11EdgeS005G022082P08LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 0 5 q11EdgeS005G022082P08LogH1 q11EdgeS005G022082P08LogH0 q11EdgeS005G022082P08LogH1_exact hBridge32
theorem q11EdgeS005G022082P08LogP0_exact : (q11EdgeS005G022082P08LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P08LogP0 := by
  have hBridge1 : q11EdgeS005G022082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P08LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P08LogP1_exact : (q11EdgeS005G022082P08LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P08LogP1 := by
  have hBridge1 : q11EdgeS005G022082P08LogP1 = N3.frac (8365472542512920556225) (1016162122219799508054721) := by simp only [q11EdgeS005G022082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P08LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P08LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge10 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (8365472542512920556225 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1 * 1016162122219799508054721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogP0 * (q11EdgeS005G022082P08LogY ^ 2)) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8365472542512920556225 : Int) * 1016162122219799508054721 = (8365472542512920556225 : Int) * 1016162122219799508054721 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P08LogP0 * (q11EdgeS005G022082P08LogY ^ 2)) = q11EdgeS005G022082P08LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 0 q11EdgeS005G022082P08LogP0 q11EdgeS005G022082P08LogP1 q11EdgeS005G022082P08LogP0_exact hBridge19
theorem q11EdgeS005G022082P08LogP2_exact : (q11EdgeS005G022082P08LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P08LogP2 := by
  have hBridge1 : q11EdgeS005G022082P08LogP2 = N3.frac (69981130859537587422918296844898163386250625) (1032585458634246753087194590697021361757530387841) := by simp only [q11EdgeS005G022082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P08LogP1 = N3.frac (8365472542512920556225) (1016162122219799508054721) := by simp only [q11EdgeS005G022082P08LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge10 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge9.trans hBridge8
  have hInt11 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1032585458634246753087194590697021361757530387841 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (8365472542512920556225 : Int) * (8365472542512920556225 : Int) * (1032585458634246753087194590697021361757530387841 : Int) = (69981130859537587422918296844898163386250625 : Int) * 1016162122219799508054721 * 1016162122219799508054721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogP1 * (q11EdgeS005G022082P08LogY ^ 2)) = N3.frac (69981130859537587422918296844898163386250625) (1032585458634246753087194590697021361757530387841) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1032585458634246753087194590697021361757530387841 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1032585458634246753087194590697021361757530387841 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (69981130859537587422918296844898163386250625 : Int) * 1032585458634246753087194590697021361757530387841 = (69981130859537587422918296844898163386250625 : Int) * 1032585458634246753087194590697021361757530387841 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P08LogP1 * (q11EdgeS005G022082P08LogY ^ 2)) = q11EdgeS005G022082P08LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 1 q11EdgeS005G022082P08LogP1 q11EdgeS005G022082P08LogP2 q11EdgeS005G022082P08LogP1_exact hBridge19
theorem q11EdgeS005G022082P08LogP3_exact : (q11EdgeS005G022082P08LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P08LogP3 := by
  have hBridge1 : q11EdgeS005G022082P08LogP3 = N3.frac (585425228699465306969076085452658635724324172285395350092253890625) (1049274231019081178320959603470694154754012775965320459081234802581047361) := by simp only [q11EdgeS005G022082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P08LogP2 = N3.frac (69981130859537587422918296844898163386250625) (1032585458634246753087194590697021361757530387841) := by simp only [q11EdgeS005G022082P08LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge10 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge9.trans hBridge8
  have hInt11 : (1032585458634246753087194590697021361757530387841 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1049274231019081178320959603470694154754012775965320459081234802581047361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (69981130859537587422918296844898163386250625 : Int) * (8365472542512920556225 : Int) * (1049274231019081178320959603470694154754012775965320459081234802581047361 : Int) = (585425228699465306969076085452658635724324172285395350092253890625 : Int) * 1032585458634246753087194590697021361757530387841 * 1016162122219799508054721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogP2 * (q11EdgeS005G022082P08LogY ^ 2)) = N3.frac (585425228699465306969076085452658635724324172285395350092253890625) (1049274231019081178320959603470694154754012775965320459081234802581047361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1049274231019081178320959603470694154754012775965320459081234802581047361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1049274231019081178320959603470694154754012775965320459081234802581047361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (585425228699465306969076085452658635724324172285395350092253890625 : Int) * 1049274231019081178320959603470694154754012775965320459081234802581047361 = (585425228699465306969076085452658635724324172285395350092253890625 : Int) * 1049274231019081178320959603470694154754012775965320459081234802581047361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P08LogP2 * (q11EdgeS005G022082P08LogY ^ 2)) = q11EdgeS005G022082P08LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 2 q11EdgeS005G022082P08LogP2 q11EdgeS005G022082P08LogP3 q11EdgeS005G022082P08LogP2_exact hBridge19
theorem q11EdgeS005G022082P08LogP4_exact : (q11EdgeS005G022082P08LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P08LogP4 := by
  have hBridge1 : q11EdgeS005G022082P08LogP4 = N3.frac (4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625) (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281) := by simp only [q11EdgeS005G022082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P08LogP3 = N3.frac (585425228699465306969076085452658635724324172285395350092253890625) (1049274231019081178320959603470694154754012775965320459081234802581047361) := by simp only [q11EdgeS005G022082P08LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge10 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge9.trans hBridge8
  have hInt11 : (1049274231019081178320959603470694154754012775965320459081234802581047361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (585425228699465306969076085452658635724324172285395350092253890625 : Int) * (8365472542512920556225 : Int) * (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 : Int) = (4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625 : Int) * 1049274231019081178320959603470694154754012775965320459081234802581047361 * 1016162122219799508054721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogP3 * (q11EdgeS005G022082P08LogY ^ 2)) = N3.frac (4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625) (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625 : Int) * 1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 = (4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625 : Int) * 1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P08LogP3 * (q11EdgeS005G022082P08LogY ^ 2)) = q11EdgeS005G022082P08LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 3 q11EdgeS005G022082P08LogP3 q11EdgeS005G022082P08LogP4 q11EdgeS005G022082P08LogP3_exact hBridge19
theorem q11EdgeS005G022082P08LogP5_exact : (q11EdgeS005G022082P08LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P08LogP5 := by
  have hBridge1 : q11EdgeS005G022082P08LogP5 = N3.frac (40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625) (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601) := by simp only [q11EdgeS005G022082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P08LogP4 = N3.frac (4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625) (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281) := by simp only [q11EdgeS005G022082P08LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge10 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge9.trans hBridge8
  have hInt11 : (1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (4897358676379724029464084814573730332675737443101122199022064801329456189393295312890625 : Int) * (8365472542512920556225 : Int) * (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 : Int) = (40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625 : Int) * 1066232729382897712445376424541661465197468908534958360135187722452996005817435631704535880641281 * 1016162122219799508054721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogP4 * (q11EdgeS005G022082P08LogY ^ 2)) = N3.frac (40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625) (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625 : Int) * 1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 = (40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625 : Int) * 1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P08LogP4 * (q11EdgeS005G022082P08LogY ^ 2)) = q11EdgeS005G022082P08LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 4 q11EdgeS005G022082P08LogP4 q11EdgeS005G022082P08LogP5 q11EdgeS005G022082P08LogP4_exact hBridge19
theorem q11EdgeS005G022082P08LogP6_exact : (q11EdgeS005G022082P08LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P08LogP6 := by
  have hBridge1 : q11EdgeS005G022082P08LogP6 = N3.frac (342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625) (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321) := by simp only [q11EdgeS005G022082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P08LogP5 = N3.frac (40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625) (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601) := by simp only [q11EdgeS005G022082P08LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge10 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge9.trans hBridge8
  have hInt11 : (1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (40968719538092001270341418309980419204263140718372918627183229234910343477107462367024200063892294787587890625 : Int) * (8365472542512920556225 : Int) * (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 : Int) = (342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625 : Int) * 1083465313069934519377642898645408352592468914006214244394964107418325997836736418676279541602244904894086196214319537601 * 1016162122219799508054721 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P08LogP5 * (q11EdgeS005G022082P08LogY ^ 2)) = N3.frac (342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625) (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625 : Int) * 1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 = (342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625 : Int) * 1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P08LogP5 * (q11EdgeS005G022082P08LogY ^ 2)) = q11EdgeS005G022082P08LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08LogY ^ 2) 5 q11EdgeS005G022082P08LogP5 q11EdgeS005G022082P08LogP6 q11EdgeS005G022082P08LogP5_exact hBridge19
def q11EdgeS005G022082P08LogPositive : QI := ⟨((140512467937 : Rat) / 274877906944), ((562049871751 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P08LogPositive_exact : logPos q11EdgeS005G022082P08LogArgument q11EdgeS005G022082P08LogK = q11EdgeS005G022082P08LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P08LogArgument q11EdgeS005G022082P08LogK q11EdgeS005G022082P08LogDown q11EdgeS005G022082P08LogUp q11EdgeS005G022082P08LogY q11EdgeS005G022082P08LogH0 q11EdgeS005G022082P08LogP6 q11EdgeS005G022082P08LogPositive
    q11EdgeS005G022082P08LogDown_exact q11EdgeS005G022082P08LogUp_exact q11EdgeS005G022082P08LogY_exact q11EdgeS005G022082P08LogH0_exact q11EdgeS005G022082P08LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P08LogDown = N3.frac (458292856673) (549755813888) := by simp only [q11EdgeS005G022082P08LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P08LogUp = N3.frac (916585713347) (1099511627776) := by simp only [q11EdgeS005G022082P08LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P08LogY = N3.frac (-91462957215) (1008048670561) := by simp only [q11EdgeS005G022082P08LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P08LogH0 = N3.frac (11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436) (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611) := by simp only [q11EdgeS005G022082P08LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P08LogP6 = N3.frac (342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625) (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321) := by simp only [q11EdgeS005G022082P08LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 549755813888 < (458292856673 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P08LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1008048670561 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-91462957215 : Int) * 1 < (0 : Int) * 1008048670561 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P08LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082P08LogY) = N3.frac (91462957215) (1008048670561) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-91462957215) (1008048670561))
  have hInt18 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-91462957215 : Int) * (11950985926776823471886340849257443969495939917774822164859577787628411383449018203421785311913459711532577964167532514436 : Int) * (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 : Int) = (-1093072514497855728062748148438540362302266917815649177668785239672821746682816511073322916582456195378530420415306829459981237855740 : Int) * 1008048670561 * 11918118443769279713154071885099491878517158054068356688344605181601585976204100605439074957624693953834948158357514913611 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0) = N3.frac (-1093072514497855728062748148438540362302266917815649177668785239672821746682816511073322916582456195378530420415306829459981237855740) (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-1093072514497855728062748148438540362302266917815649177668785239672821746682816511073322916582456195378530420415306829459981237855740 : Int) * (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 : Int) = (-2186145028995711456125496296877080724604533835631298355337570479345643493365633022146645833164912390757060840830613658919962475711480 : Int) * 1 * 12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) = N3.frac (-2186145028995711456125496296877080724604533835631298355337570479345643493365633022146645833164912390757060840830613658919962475711480) (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1109837808315343611488393954984997096964108239860361716947868929978109712886805728078335641888163489396587822857264773161813137343020781338836990174264154081 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (91462957215 : Int) * (342722698397821258110174428204284168286123349109340127720634922466765631533693176578923032035397945485743537816077967835449462890625 : Int) * (1109837808315343611488393954984997096964108239860361716947868929978109712886805728078335641888163489396587822857264773161813137343020781338836990174264154081 : Int) = (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375 : Int) * 1008048670561 * 1100976411880684138418961609593671339283706032291280770037086024811981005805289524186930596138076770601886468983294689592899136984531079725064321 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) = N3.frac (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375) (1109837808315343611488393954984997096964108239860361716947868929978109712886805728078335641888163489396587822857264773161813137343020781338836990174264154081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1008048670561 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-91462957215 : Int) * (-91462957215 : Int) * (1016162122219799508054721 : Int) = (8365472542512920556225 : Int) * 1008048670561 * 1008048670561 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) = N3.frac (8365472542512920556225) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082P08LogY ^ 2) = (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogY) := pow_two q11EdgeS005G022082P08LogY
  have hBridge39 : (q11EdgeS005G022082P08LogY ^ 2) = N3.frac (8365472542512920556225) (1016162122219799508054721) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 1016162122219799508054721 - (8365472542512920556225 : Int) * 1) * (1016162122219799508054721 : Int) = (1007796649677286587498496 : Int) * 1 * 1016162122219799508054721 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2)) = N3.frac (1007796649677286587498496) (1016162122219799508054721) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1109837808315343611488393954984997096964108239860361716947868929978109712886805728078335641888163489396587822857264773161813137343020781338836990174264154081 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (1016162122219799508054721 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1100701158258142902626190309428753146074735944461390696927479092278504467293915967325140420618238715461836310247894077653299581712058473475895995543486201856 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (1007796649677286587498496 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375 : Int) * 1016162122219799508054721 * (1100701158258142902626190309428753146074735944461390696927479092278504467293915967325140420618238715461836310247894077653299581712058473475895995543486201856 : Int) = (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375 : Int) * 1109837808315343611488393954984997096964108239860361716947868929978109712886805728078335641888163489396587822857264773161813137343020781338836990174264154081 * (1007796649677286587498496 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))) = N3.frac (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375) (1100701158258142902626190309428753146074735944461390696927479092278504467293915967325140420618238715461836310247894077653299581712058473475895995543486201856) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1100701158258142902626190309428753146074735944461390696927479092278504467293915967325140420618238715461836310247894077653299581712058473475895995543486201856 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375 : Int) * (550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 : Int) = (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375 : Int) * 1 * 1100701158258142902626190309428753146074735944461390696927479092278504467293915967325140420618238715461836310247894077653299581712058473475895995543486201856 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2)))) = N3.frac (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375) (550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge61 : (q11EdgeS005G022082P08LogK : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082P08LogK, Int.cast_ofNat, Int.cast_one]
  have hBridge62 : (q11EdgeS005G022082P08LogK : Rat) = N3.frac (1) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (1 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082P08LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((916585713347 : Int) * 549755813888 - (458292856673 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082P08LogUp - q11EdgeS005G022082P08LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (916585713346 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (458292856673 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 549755813888 * (916585713346 : Int) = (1 : Int) * 1099511627776 * (458292856673 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P08LogUp - q11EdgeS005G022082P08LogDown) / q11EdgeS005G022082P08LogDown) = N3.frac (1) (916585713346) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-2186145028995711456125496296877080724604533835631298355337570479345643493365633022146645833164912390757060840830613658919962475711480 : Int) * 550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 - (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375 : Int) * 12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771) * (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) = (-1101594817965611084406247708815034695802659997981434291748144573568054182307678888947072929365445900567645033951913612226266838062800872809323409716110670165 : Int) * 12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 * 550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) = N3.frac (-1101594817965611084406247708815034695802659997981434291748144573568054182307678888947072929365445900567645033951913612226266838062800872809323409716110670165) (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (1 : Int) * (693147180559945309417 : Int) * (1000000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082P08LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (1000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-1101594817965611084406247708815034695802659997981434291748144573568054182307678888947072929365445900567645033951913612226266838062800872809323409716110670165 : Int) * 1000000000000000000000 + (693147180559945309417 : Int) * 6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208) * (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 : Int) = (1475629165985931134964231085017095991468891111973359392452347797540844991116801123462718364367559720104320471872507707552146292769581184619856877930085408111659003502943143 : Int) * 6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 * 1000000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) + ((q11EdgeS005G022082P08LogK : Rat) * L2.lo)) = N3.frac (1475629165985931134964231085017095991468891111973359392452347797540844991116801123462718364367559720104320471872507707552146292769581184619856877930085408111659003502943143) (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-2186145028995711456125496296877080724604533835631298355337570479345643493365633022146645833164912390757060840830613658919962475711480 : Int) * 550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 + (31346431500169274779748355483035532163655559757800084458595067386212627216398633840375477349831676653461463591734673711237860384659964599609375 : Int) * 12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771) * (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) = (-1101594817964921462913243984769880231982033216273833869433472971709965090825182211148312159420957640065948737065537460027248675241153639880860890494919263915 : Int) * 12014043452830156648657509587938369933355837692431520717103731857149910720081684996509554716715200150547814198652648210009299313905771 * 550350579129071451313095154714376573037367972230695348463739546139252233646957983662570210309119357730918155123947038826649790856029236737947997771743100928 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) = N3.frac (-1101594817964921462913243984769880231982033216273833869433472971709965090825182211148312159420957640065948737065537460027248675241153639880860890494919263915) (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (916585713346 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-1101594817964921462913243984769880231982033216273833869433472971709965090825182211148312159420957640065948737065537460027248675241153639880860890494919263915 : Int) * 916585713346 + (1 : Int) * 6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208) * (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) = (-1101594817958316672676747544264466988335952994203137802563754253220428195315932648228367116539859091373492502928872226303408986111453431188496023362674116267 : Int) * 6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 * 916585713346 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) + ((q11EdgeS005G022082P08LogUp - q11EdgeS005G022082P08LogDown) / q11EdgeS005G022082P08LogDown)) = N3.frac (-1101594817958316672676747544264466988335952994203137802563754253220428195315932648228367116539859091373492502928872226303408986111453431188496023362674116267) (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (1 : Int) * (693147180559945309418 : Int) * (500000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082P08LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (500000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (500000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-1101594817958316672676747544264466988335952994203137802563754253220428195315932648228367116539859091373492502928872226303408986111453431188496023362674116267 : Int) * 500000000000000000000 + (346573590279972654709 : Int) * 6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208) * (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 : Int) = (1475629165989409381526976189292316620889720432156233419460309723067541976278032820414697804768495535445526451857001773245952917972575940864478409441798853537702241177412697 : Int) * 6053856370419785964444046701858142303411047694537648833101135007531774570116537820288272313400312935040099706363417427093147699416321604117427975489174110208 * 500000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) + ((q11EdgeS005G022082P08LogUp - q11EdgeS005G022082P08LogDown) / q11EdgeS005G022082P08LogDown)) + ((q11EdgeS005G022082P08LogK : Rat) * L2.hi)) = N3.frac (1475629165989409381526976189292316620889720432156233419460309723067541976278032820414697804768495535445526451857001773245952917972575940864478409441798853537702241177412697) (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (562049871748 : Int) * 2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 ≤ (1475629165985931134964231085017095991468891111973359392452347797540844991116801123462718364367559720104320471872507707552146292769581184619856877930085408111659003502943143 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (1475629165985931134964231085017095991468891111973359392452347797540844991116801123462718364367559720104320471872507707552146292769581184619856877930085408111659003502943143 : Int) * 1099511627776 < ((562049871748 : Int)+1) * 2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) + ((q11EdgeS005G022082P08LogK : Rat) * L2.lo))) = N3.frac (562049871748) 1099511627776 := root129_rdn_cert (562049871748 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((562049871751 : Int)-1) * 2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 < (1475629165989409381526976189292316620889720432156233419460309723067541976278032820414697804768495535445526451857001773245952917972575940864478409441798853537702241177412697 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (1475629165989409381526976189292316620889720432156233419460309723067541976278032820414697804768495535445526451857001773245952917972575940864478409441798853537702241177412697 : Int) * 1099511627776 ≤ (562049871751 : Int) * 2886703667840855581495307303361006881433032843846153656530921462789428029115933332580696255397945849914598324948986733957837915142212678965295779938304000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) + ((q11EdgeS005G022082P08LogUp - q11EdgeS005G022082P08LogDown) / q11EdgeS005G022082P08LogDown)) + ((q11EdgeS005G022082P08LogK : Rat) * L2.hi))) = N3.frac (562049871751) 1099511627776 := root129_rup_cert (562049871751 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082P08LogPositive.lo = N3.frac (140512467937) (274877906944) := by simp only [q11EdgeS005G022082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082P08LogPositive.hi = N3.frac (562049871751) (1099511627776) := by simp only [q11EdgeS005G022082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (562049871748 : Int) * 274877906944 = (140512467937 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) + ((q11EdgeS005G022082P08LogK : Rat) * L2.lo))) = q11EdgeS005G022082P08LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (562049871751 : Int) * 1099511627776 = (562049871751 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082P08LogY * q11EdgeS005G022082P08LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P08LogY) * q11EdgeS005G022082P08LogP6) / ((1 : Rat) - (q11EdgeS005G022082P08LogY ^ 2))))) + ((q11EdgeS005G022082P08LogUp - q11EdgeS005G022082P08LogDown) / q11EdgeS005G022082P08LogDown)) + ((q11EdgeS005G022082P08LogK : Rat) * L2.hi))) = q11EdgeS005G022082P08LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082P08LogValue : QI := ⟨((140512467937 : Rat) / 274877906944), ((562049871751 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P08LogValue_exact : logI q11EdgeS005G022082P08LogArgument = q11EdgeS005G022082P08LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P08LogArgument q11EdgeS005G022082P08LogK q11EdgeS005G022082P08LogPositive q11EdgeS005G022082P08LogValue q11EdgeS005G022082P08LogK_exact q11EdgeS005G022082P08LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P08LogArgument = N3.frac (5414234919819898989090251902393342944939361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P08LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (5414234919819898989090251902393342944939361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P08LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P08LogPositive.lo = N3.frac (140512467937) (274877906944) := by simp only [q11EdgeS005G022082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P08LogPositive.hi = N3.frac (562049871751) (1099511627776) := by simp only [q11EdgeS005G022082P08LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P08LogValue.lo = N3.frac (140512467937) (274877906944) := by simp only [q11EdgeS005G022082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P08LogValue.hi = N3.frac (562049871751) (1099511627776) := by simp only [q11EdgeS005G022082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (140512467937 : Int) * 274877906944 = (140512467937 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P08LogPositive.lo = q11EdgeS005G022082P08LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (562049871751 : Int) * 1099511627776 = (562049871751 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P08LogPositive.hi = q11EdgeS005G022082P08LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P08AtanMagnitude : Rat := ((1724293401322225246769 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082P08AtanReduced : Rat := ((1562385095287500000000 : Rat) / 1724293401322225246769)
def q11EdgeS005G022082P08AtanRatio : Rat := ((1076660177183324259693 : Rat) / 11584328891151400987076)
def q11EdgeS005G022082P08AtanDown : Rat := ((102189811347 : Rat) / 1099511627776)
def q11EdgeS005G022082P08AtanUp : Rat := ((25547452837 : Rat) / 274877906944)
def q11EdgeS005G022082P08AtanIndex : Nat := 3
theorem q11EdgeS005G022082P08AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P08AtanArgument = q11EdgeS005G022082P08AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P08AtanArgument = N3.frac (-1724293401322225246769) (1562385095287500000000) := by simp only [q11EdgeS005G022082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1724293401322225246769 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P08AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G022082P08AtanArgument) = N3.frac (1724293401322225246769) (1562385095287500000000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1724293401322225246769) (1562385095287500000000))
  have hBridge8 : q11EdgeS005G022082P08AtanMagnitude = N3.frac (1724293401322225246769) (1562385095287500000000) := by simp only [q11EdgeS005G022082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1724293401322225246769 : Int) * 1562385095287500000000 = (1724293401322225246769 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G022082P08AtanArgument) = q11EdgeS005G022082P08AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G022082P08AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P08AtanMagnitude = q11EdgeS005G022082P08AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P08AtanMagnitude = N3.frac (1724293401322225246769) (1562385095287500000000) := by simp only [q11EdgeS005G022082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 1562385095287500000000 < (1724293401322225246769 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 1562385095287500000000 * (1724293401322225246769 : Int) = (1562385095287500000000 : Int) * 1 * (1724293401322225246769 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G022082P08AtanMagnitude) = N3.frac (1562385095287500000000) (1724293401322225246769) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G022082P08AtanReduced = N3.frac (1562385095287500000000) (1724293401322225246769) := by simp only [q11EdgeS005G022082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1562385095287500000000 : Int) * 1724293401322225246769 = (1562385095287500000000 : Int) * 1724293401322225246769 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G022082P08AtanMagnitude) = q11EdgeS005G022082P08AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G022082P08AtanIndex_exact : atIdx q11EdgeS005G022082P08AtanReduced = q11EdgeS005G022082P08AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P08AtanReduced = N3.frac (1562385095287500000000) (1724293401322225246769) := by simp only [q11EdgeS005G022082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1724293401322225246769 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1724293401322225246769 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P08AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (8 : Int) := by decide +kernel
  have hInt23 : 0 < (1724293401322225246769 : Int) := by decide +kernel
  have hInt24 : (3 : Int) * 1724293401322225246769 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge25 : ((3 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P08AtanReduced := by simpa only [hBridge21, hBridge1] using N3.le hInt22 hInt23 hInt24
  have hBridge26 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hBridge27 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt28 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (5 : Int) * 1 * (8 : Int) = (5 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge33 : ((5 : Rat) / (8 : Rat)) = N3.frac (5) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge26 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hInt34 : 0 < (8 : Int) := by decide +kernel
  have hInt35 : 0 < (1724293401322225246769 : Int) := by decide +kernel
  have hInt36 : (5 : Int) * 1724293401322225246769 ≤ (1562385095287500000000 : Int) * 8 := by decide +kernel
  have hBridge37 : ((5 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082P08AtanReduced := by simpa only [hBridge33, hBridge1] using N3.le hInt34 hInt35 hInt36
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_neg (not_lt_of_ge hBridge25), if_neg (not_lt_of_ge hBridge37), q11EdgeS005G022082P08AtanIndex]
theorem q11EdgeS005G022082P08AtanRatio_exact : (q11EdgeS005G022082P08AtanReduced - (q11EdgeS005G022082P08AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P08AtanReduced * ((q11EdgeS005G022082P08AtanIndex : Rat) / 4)) = q11EdgeS005G022082P08AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P08AtanReduced = N3.frac (1562385095287500000000) (1724293401322225246769) := by simp only [q11EdgeS005G022082P08AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge3 : (q11EdgeS005G022082P08AtanIndex : Rat) = (3 : Rat) := by simp only [q11EdgeS005G022082P08AtanIndex, Nat.cast_ofNat]
  have hBridge4 : (q11EdgeS005G022082P08AtanIndex : Rat) = N3.frac (3) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (3 : Int) * 1 * (4 : Int) = (3 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat)) = N3.frac (3) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6897173605288900987076 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1562385095287500000000 : Int) * 4 - (3 : Int) * 1724293401322225246769) * (6897173605288900987076 : Int) = (1076660177183324259693 : Int) * 1724293401322225246769 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P08AtanReduced - ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1076660177183324259693) (6897173605288900987076) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1562385095287500000000 : Int) * (3 : Int) * (1724293401322225246769 : Int) = (1171788821465625000000 : Int) * 1724293401322225246769 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P08AtanReduced * ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat))) = N3.frac (1171788821465625000000) (1724293401322225246769) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1724293401322225246769 + (1171788821465625000000 : Int) * 1) * (1724293401322225246769 : Int) = (2896082222787850246769 : Int) * 1 * 1724293401322225246769 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P08AtanReduced * ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat)))) = N3.frac (2896082222787850246769) (1724293401322225246769) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (6897173605288900987076 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1724293401322225246769 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11584328891151400987076 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2896082222787850246769 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1076660177183324259693 : Int) * 1724293401322225246769 * (11584328891151400987076 : Int) = (1076660177183324259693 : Int) * 6897173605288900987076 * (2896082222787850246769 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P08AtanReduced - ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P08AtanReduced * ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1076660177183324259693) (11584328891151400987076) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P08AtanRatio = N3.frac (1076660177183324259693) (11584328891151400987076) := by simp only [q11EdgeS005G022082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (11584328891151400987076 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (11584328891151400987076 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1076660177183324259693 : Int) * 11584328891151400987076 = (1076660177183324259693 : Int) * 11584328891151400987076 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P08AtanReduced - ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P08AtanReduced * ((q11EdgeS005G022082P08AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P08AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P08AtanDown_exact : rdn q11EdgeS005G022082P08AtanRatio = q11EdgeS005G022082P08AtanDown := by
  have hBridge1 : q11EdgeS005G022082P08AtanRatio = N3.frac (1076660177183324259693) (11584328891151400987076) := by simp only [q11EdgeS005G022082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11584328891151400987076 : Nat) := by decide +kernel
  have hInt3 : (102189811347 : Int) * 11584328891151400987076 ≤ (1076660177183324259693 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1076660177183324259693 : Int) * 1099511627776 < ((102189811347 : Int)+1) * 11584328891151400987076 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P08AtanRatio) = N3.frac (102189811347) 1099511627776 := root129_rdn_cert (102189811347 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (102189811347 : Int) * 1099511627776 = (102189811347 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P08AtanRatio) = q11EdgeS005G022082P08AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P08AtanUp_exact : rup q11EdgeS005G022082P08AtanRatio = q11EdgeS005G022082P08AtanUp := by
  have hBridge1 : q11EdgeS005G022082P08AtanRatio = N3.frac (1076660177183324259693) (11584328891151400987076) := by simp only [q11EdgeS005G022082P08AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (11584328891151400987076 : Nat) := by decide +kernel
  have hInt3 : ((102189811348 : Int)-1) * 11584328891151400987076 < (1076660177183324259693 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1076660177183324259693 : Int) * 1099511627776 ≤ (102189811348 : Int) * 11584328891151400987076 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P08AtanRatio) = N3.frac (102189811348) 1099511627776 := root129_rup_cert (102189811348 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P08AtanUp = N3.frac (25547452837) (274877906944) := by simp only [q11EdgeS005G022082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (102189811348 : Int) * 274877906944 = (25547452837 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P08AtanRatio) = q11EdgeS005G022082P08AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P08AtanH0 : Rat := ((991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397 : Rat) / (385 * 2 ^ 400))
def q11EdgeS005G022082P08AtanH1 : Rat := ((818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521 : Rat) / (1155 * 2 ^ 320))
def q11EdgeS005G022082P08AtanH2 : Rat := ((135213407830985337462326824287826343738113013999997742819324735295184947957 : Rat) / (385 * 2 ^ 240))
def q11EdgeS005G022082P08AtanH3 : Rat := ((15969271593370761266189214010705624592871158168951 : Rat) / (77 * 2 ^ 160))
def q11EdgeS005G022082P08AtanH4 : Rat := ((13204199197872701872178255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G022082P08AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P08AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P08AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P08AtanP1 : Rat := ((10442757543135449954409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G022082P08AtanP2 : Rat := ((109051185104712338915225528404323400178539281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G022082P08AtanP3 : Rat := ((1138795085840095000102824530487535995364167162457221591071665639929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G022082P08AtanP4 : Rat := ((11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G022082P08AtanP5 : Rat := ((124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G022082P08AtanP6 : Rat := ((1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G022082P08AtanH6_exact : hsum (-q11EdgeS005G022082P08AtanDown ^ 2) 6 0 = q11EdgeS005G022082P08AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge8 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (-10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P08AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P08AtanH5_exact : hsum (-q11EdgeS005G022082P08AtanDown ^ 2) 5 1 = q11EdgeS005G022082P08AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge8 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (-10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P08AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P08AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-10442757543135449954409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH6)) = q11EdgeS005G022082P08AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P08AtanDown ^ 2) 5 0 q11EdgeS005G022082P08AtanH6 q11EdgeS005G022082P08AtanH5 q11EdgeS005G022082P08AtanH6_exact hBridge33
private theorem root158SharedFracBridge_011e38002bf45f8c : q11EdgeS005G022082P08AtanH4 = N3.frac (13204199197872701872178255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanH4_exact : hsum (-q11EdgeS005G022082P08AtanDown ^ 2) 4 2 = q11EdgeS005G022082P08AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge8 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (-10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P08AtanH4 = N3.frac (13204199197872701872178255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_011e38002bf45f8c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P08AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P08AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10442757543135449954409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-10442757543135449954409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH5) = N3.frac (-10442757543135449954409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-10442757543135449954409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13204199197872701872178255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH5)) = N3.frac (13204199197872701872178255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13204199197872701872178255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13204199197872701872178255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH5)) = q11EdgeS005G022082P08AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P08AtanDown ^ 2) 4 1 q11EdgeS005G022082P08AtanH5 q11EdgeS005G022082P08AtanH4 q11EdgeS005G022082P08AtanH5_exact hBridge33
private theorem root158SharedFracBridge_0facba528fd44b39 : q11EdgeS005G022082P08AtanH3 = N3.frac (15969271593370761266189214010705624592871158168951) (((77 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanH3_exact : hsum (-q11EdgeS005G022082P08AtanDown ^ 2) 3 3 = q11EdgeS005G022082P08AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge8 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (-10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P08AtanH3 = N3.frac (15969271593370761266189214010705624592871158168951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0facba528fd44b39
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P08AtanH4 = N3.frac (13204199197872701872178255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_011e38002bf45f8c
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-10442757543135449954409 : Int) * (13204199197872701872178255 : Int) * (((11 * 2 ^ 160 : Nat) : Int) : Int) = (-15320916752738690578759878453355517620585686255 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH4) = N3.frac (-15320916752738690578759878453355517620585686255) (((11 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 160 : Nat) : Int) + (-15320916752738690578759878453355517620585686255 : Int) * 7) * (((77 * 2 ^ 160 : Nat) : Int) : Int) = (15969271593370761266189214010705624592871158168951 : Int) * 7 * ((11 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH4)) = N3.frac (15969271593370761266189214010705624592871158168951) (((77 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt31 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt32 : (15969271593370761266189214010705624592871158168951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) = (15969271593370761266189214010705624592871158168951 : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH4)) = q11EdgeS005G022082P08AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P08AtanDown ^ 2) 3 2 q11EdgeS005G022082P08AtanH4 q11EdgeS005G022082P08AtanH3 q11EdgeS005G022082P08AtanH4_exact hBridge33
private theorem root158SharedFracBridge_10bbcf552fc49758 : q11EdgeS005G022082P08AtanH2 = N3.frac (135213407830985337462326824287826343738113013999997742819324735295184947957) (((385 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanH2_exact : hsum (-q11EdgeS005G022082P08AtanDown ^ 2) 2 4 = q11EdgeS005G022082P08AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge8 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (-10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P08AtanH2 = N3.frac (135213407830985337462326824287826343738113013999997742819324735295184947957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10bbcf552fc49758
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P08AtanH3 = N3.frac (15969271593370761266189214010705624592871158168951) (((77 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_0facba528fd44b39
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((77 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt22 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt23 : (-10442757543135449954409 : Int) * (15969271593370761266189214010705624592871158168951 : Int) * (((77 * 2 ^ 240 : Nat) : Int) : Int) = (-166763231390051183117416653875676396120649211884983391207788440869354959 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((77 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH3) = N3.frac (-166763231390051183117416653875676396120649211884983391207788440869354959) (((77 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((77 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 77 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 76)
  have hInt27 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((77 * 2 ^ 240 : Nat) : Int) + (-166763231390051183117416653875676396120649211884983391207788440869354959 : Int) * 5) * (((385 * 2 ^ 240 : Nat) : Int) : Int) = (135213407830985337462326824287826343738113013999997742819324735295184947957 : Int) * 5 * ((77 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH3)) = N3.frac (135213407830985337462326824287826343738113013999997742819324735295184947957) (((385 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (135213407830985337462326824287826343738113013999997742819324735295184947957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) = (135213407830985337462326824287826343738113013999997742819324735295184947957 : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH3)) = q11EdgeS005G022082P08AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P08AtanDown ^ 2) 2 3 q11EdgeS005G022082P08AtanH3 q11EdgeS005G022082P08AtanH2 q11EdgeS005G022082P08AtanH3_exact hBridge33
private theorem root158SharedFracBridge_fc2af8130f5995d7 : q11EdgeS005G022082P08AtanH1 = N3.frac (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521) (((1155 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanH1_exact : hsum (-q11EdgeS005G022082P08AtanDown ^ 2) 1 5 = q11EdgeS005G022082P08AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge8 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (-10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P08AtanH1 = N3.frac (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc2af8130f5995d7
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P08AtanH2 = N3.frac (135213407830985337462326824287826343738113013999997742819324735295184947957) (((385 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_10bbcf552fc49758
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((385 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt22 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10442757543135449954409 : Int) * (135213407830985337462326824287826343738113013999997742819324735295184947957 : Int) * (((385 * 2 ^ 320 : Nat) : Int) : Int) = (-1412000834560072051833306410199753802250134325687977601191466738661251389377922984008998687692413 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((385 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH2) = N3.frac (-1412000834560072051833306410199753802250134325687977601191466738661251389377922984008998687692413) (((385 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 320 : Nat) : Int) + (-1412000834560072051833306410199753802250134325687977601191466738661251389377922984008998687692413 : Int) * 3) * (((1155 * 2 ^ 320 : Nat) : Int) : Int) = (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521 : Int) * 3 * ((385 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH2)) = N3.frac (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521) (((1155 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt31 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt32 : (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) = (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521 : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH2)) = q11EdgeS005G022082P08AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P08AtanDown ^ 2) 1 4 q11EdgeS005G022082P08AtanH2 q11EdgeS005G022082P08AtanH1 q11EdgeS005G022082P08AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f17b68ab6f595878 : q11EdgeS005G022082P08AtanH0 = N3.frac (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397) (((385 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanH0_exact : hsum (-q11EdgeS005G022082P08AtanDown ^ 2) 0 6 = q11EdgeS005G022082P08AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge8 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (-10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P08AtanH0 = N3.frac (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f17b68ab6f595878
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P08AtanH1 = N3.frac (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521) (((1155 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_fc2af8130f5995d7
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((1155 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1155 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 1154)
  have hInt22 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt23 : (-10442757543135449954409 : Int) * (818119006325870165566583437644678302715290838130247383626036618795570840257412842806813407407504521 : Int) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (-2847806141497319856539024519575360502590468983922563508916241999679233720070056869563306797793574623702422777751303794363 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1155 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH1) = N3.frac (-2847806141497319856539024519575360502590468983922563508916241999679233720070056869563306797793574623702422777751303794363) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt27 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt28 : ((1 : Int) * ((385 * 2 ^ 400 : Nat) : Int) + (-2847806141497319856539024519575360502590468983922563508916241999679233720070056869563306797793574623702422777751303794363 : Int) * 1) * (((385 * 2 ^ 400 : Nat) : Int) : Int) = (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397 : Int) * 1 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH1)) = N3.frac (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397) (((385 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt31 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) = (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397 : Int) * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P08AtanDown ^ 2)) * q11EdgeS005G022082P08AtanH1)) = q11EdgeS005G022082P08AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P08AtanDown ^ 2) 0 5 q11EdgeS005G022082P08AtanH1 q11EdgeS005G022082P08AtanH0 q11EdgeS005G022082P08AtanH1_exact hBridge33
theorem q11EdgeS005G022082P08AtanP0_exact : (q11EdgeS005G022082P08AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P08AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P08AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_9cb6e43aa0c61829 : q11EdgeS005G022082P08AtanP1 = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanP1_exact : (q11EdgeS005G022082P08AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P08AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P08AtanP1 = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9cb6e43aa0c61829
  have hBridge2 : q11EdgeS005G022082P08AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P08AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge10 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (10442757543135449954409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P08AtanP0 * (q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10442757543135449954409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (10442757543135449954409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P08AtanP0 * (q11EdgeS005G022082P08AtanDown ^ 2)) = q11EdgeS005G022082P08AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08AtanDown ^ 2) 0 q11EdgeS005G022082P08AtanP0 q11EdgeS005G022082P08AtanP1 q11EdgeS005G022082P08AtanP0_exact hBridge19
private theorem root158SharedFracBridge_25c06bcce984fad7 : q11EdgeS005G022082P08AtanP2 = N3.frac (109051185104712338915225528404323400178539281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanP2_exact : (q11EdgeS005G022082P08AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P08AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P08AtanP2 = N3.frac (109051185104712338915225528404323400178539281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25c06bcce984fad7
  have hBridge2 : q11EdgeS005G022082P08AtanP1 = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_9cb6e43aa0c61829
  have hBridge3 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge10 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10442757543135449954409 : Int) * (10442757543135449954409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (109051185104712338915225528404323400178539281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P08AtanP1 * (q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (109051185104712338915225528404323400178539281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (109051185104712338915225528404323400178539281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (109051185104712338915225528404323400178539281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P08AtanP1 * (q11EdgeS005G022082P08AtanDown ^ 2)) = q11EdgeS005G022082P08AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08AtanDown ^ 2) 1 q11EdgeS005G022082P08AtanP1 q11EdgeS005G022082P08AtanP2 q11EdgeS005G022082P08AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4a330ce338fa56d1 : q11EdgeS005G022082P08AtanP3 = N3.frac (1138795085840095000102824530487535995364167162457221591071665639929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanP3_exact : (q11EdgeS005G022082P08AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P08AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P08AtanP3 = N3.frac (1138795085840095000102824530487535995364167162457221591071665639929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a330ce338fa56d1
  have hBridge2 : q11EdgeS005G022082P08AtanP2 = N3.frac (109051185104712338915225528404323400178539281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_25c06bcce984fad7
  have hBridge3 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge10 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (109051185104712338915225528404323400178539281 : Int) * (10442757543135449954409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (1138795085840095000102824530487535995364167162457221591071665639929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P08AtanP2 * (q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (1138795085840095000102824530487535995364167162457221591071665639929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1138795085840095000102824530487535995364167162457221591071665639929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (1138795085840095000102824530487535995364167162457221591071665639929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P08AtanP2 * (q11EdgeS005G022082P08AtanDown ^ 2)) = q11EdgeS005G022082P08AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08AtanDown ^ 2) 2 q11EdgeS005G022082P08AtanP2 q11EdgeS005G022082P08AtanP3 q11EdgeS005G022082P08AtanP2_exact hBridge19
private theorem root158SharedFracBridge_1a85f985b8095659 : q11EdgeS005G022082P08AtanP4 = N3.frac (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanP4_exact : (q11EdgeS005G022082P08AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P08AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P08AtanP4 = N3.frac (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a85f985b8095659
  have hBridge2 : q11EdgeS005G022082P08AtanP3 = N3.frac (1138795085840095000102824530487535995364167162457221591071665639929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4a330ce338fa56d1
  have hBridge3 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge10 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1138795085840095000102824530487535995364167162457221591071665639929 : Int) * (10442757543135449954409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P08AtanP3 * (q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P08AtanP3 * (q11EdgeS005G022082P08AtanDown ^ 2)) = q11EdgeS005G022082P08AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08AtanDown ^ 2) 3 q11EdgeS005G022082P08AtanP3 q11EdgeS005G022082P08AtanP4 q11EdgeS005G022082P08AtanP3_exact hBridge19
private theorem root158SharedFracBridge_e937f38b347a89b7 : q11EdgeS005G022082P08AtanP5 = N3.frac (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanP5_exact : (q11EdgeS005G022082P08AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P08AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P08AtanP5 = N3.frac (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e937f38b347a89b7
  have hBridge2 : q11EdgeS005G022082P08AtanP4 = N3.frac (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_1a85f985b8095659
  have hBridge3 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge10 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (11892160972742234296618590750582306416039833248777880062493183375865954286827074859996961 : Int) * (10442757543135449954409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P08AtanP4 * (q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P08AtanP4 * (q11EdgeS005G022082P08AtanDown ^ 2)) = q11EdgeS005G022082P08AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08AtanDown ^ 2) 4 q11EdgeS005G022082P08AtanP4 q11EdgeS005G022082P08AtanP5 q11EdgeS005G022082P08AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b20c37322d797d23 : q11EdgeS005G022082P08AtanP6 = N3.frac (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanP6_exact : (q11EdgeS005G022082P08AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P08AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P08AtanP6 = N3.frac (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b20c37322d797d23
  have hBridge2 : q11EdgeS005G022082P08AtanP5 = N3.frac (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_e937f38b347a89b7
  have hBridge3 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (102189811347 : Int) * (102189811347 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (10442757543135449954409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P08AtanDown ^ 2) = (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanDown) := pow_two q11EdgeS005G022082P08AtanDown
  have hBridge10 : (q11EdgeS005G022082P08AtanDown ^ 2) = N3.frac (10442757543135449954409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (124186953702284977257269512681859196268465467341392066154024928293838770044790941749904938838880241425328551049 : Int) * (10442757543135449954409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P08AtanP5 * (q11EdgeS005G022082P08AtanDown ^ 2)) = N3.frac (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P08AtanP5 * (q11EdgeS005G022082P08AtanDown ^ 2)) = q11EdgeS005G022082P08AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P08AtanDown ^ 2) 5 q11EdgeS005G022082P08AtanP5 q11EdgeS005G022082P08AtanP6 q11EdgeS005G022082P08AtanP5_exact hBridge19
def q11EdgeS005G022082P08AtanSeries : QI := ⟨((122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169 : Rat) / (385 * 2 ^ 520)), ((122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759 : Rat) / (385 * 2 ^ 520))⟩
def q11EdgeS005G022082P08AtanShifted : QI := ⟨((92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377 : Rat) / (36716461181640625 * 2 ^ 520)), ((92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G022082P08AtanPositive : QI := ⟨((105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377 : Rat) / (36716461181640625 * 2 ^ 520)), ((105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983 : Rat) / (36716461181640625 * 2 ^ 520))⟩
def q11EdgeS005G022082P08AtanValue : QI := ⟨((-917674787695 : Rat) / 1099511627776), ((-917674787693 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_1a669e7d5e9050bf : q11EdgeS005G022082P08AtanSeries.lo = N3.frac (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_88f300b42ae75575 : q11EdgeS005G022082P08AtanSeries.hi = N3.frac (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759) (((385 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanSeries_exact : atser q11EdgeS005G022082P08AtanRatio = q11EdgeS005G022082P08AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P08AtanRatio q11EdgeS005G022082P08AtanDown q11EdgeS005G022082P08AtanUp q11EdgeS005G022082P08AtanH0 q11EdgeS005G022082P08AtanP6 q11EdgeS005G022082P08AtanSeries
    q11EdgeS005G022082P08AtanDown_exact q11EdgeS005G022082P08AtanUp_exact q11EdgeS005G022082P08AtanH0_exact q11EdgeS005G022082P08AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P08AtanDown = N3.frac (102189811347) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P08AtanUp = N3.frac (25547452837) (274877906944) := by simp only [q11EdgeS005G022082P08AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P08AtanH0 = N3.frac (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397) (((385 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_f17b68ab6f595878
  have hBridge7 : q11EdgeS005G022082P08AtanP6 = N3.frac (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_b20c37322d797d23
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (102189811347 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082P08AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((385 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt14 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt15 : (102189811347 : Int) * (991318396921962487160989856701584211114346261255328488930887610268470100756413803062850154215059490479120298431756481155397 : Int) * (((385 * 2 ^ 440 : Nat) : Int) : Int) = (101302639966265812043992463074115454209808865082916793682361982614594619618608008535259468043366786198443245939259534763114580020889759 : Int) * 1099511627776 * ((385 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanH0) = N3.frac (101302639966265812043992463074115454209808865082916793682361982614594619618608008535259468043366786198443245939259534763114580020889759) (((385 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (102189811347 : Int) * (1296854247533549339806101749071042038453018687570263185426081253549675924820333010375056987540631101463821059817876978024433079125041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (132525290900009047088101935297056518410220299405470728725830523113734656850377585199943667271151221755908689648554450562371281112414263613640227 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanP6) = N3.frac (132525290900009047088101935297056518410220299405470728725830523113734656850377585199943667271151221755908689648554450562371281112414263613640227) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (132525290900009047088101935297056518410220299405470728725830523113734656850377585199943667271151221755908689648554450562371281112414263613640227 : Int) * 1 * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (10194253146154542083700148869004347570016946108113132978910040239518050526952121938457205174703940135069899203734957735567021624031866431818479 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanP6) / (13 : Rat)) = N3.frac (10194253146154542083700148869004347570016946108113132978910040239518050526952121938457205174703940135069899203734957735567021624031866431818479) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt30 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt31 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt32 : ((101302639966265812043992463074115454209808865082916793682361982614594619618608008535259468043366786198443245939259534763114580020889759 : Int) * ((1 * 2 ^ 520 : Nat) : Int) - (10194253146154542083700148869004347570016946108113132978910040239518050526952121938457205174703940135069899203734957735567021624031866431818479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanH0) - ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanP6) / (13 : Rat))) = N3.frac (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((385 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt35 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt36 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt37 : ((101302639966265812043992463074115454209808865082916793682361982614594619618608008535259468043366786198443245939259534763114580020889759 : Int) * ((1 * 2 ^ 520 : Nat) : Int) + (10194253146154542083700148869004347570016946108113132978910040239518050526952121938457205174703940135069899203734957735567021624031866431818479 : Int) * ((385 * 2 ^ 440 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (122467377050347511982467758952260573065912250733076344671411684763521855679757675643773624768379431300912472724266115176248502268803323517586450248637162565999 : Int) * ((385 * 2 ^ 440 : Nat) : Int) * ((1 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanH0) + ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanP6) / (13 : Rat))) = N3.frac (122467377050347511982467758952260573065912250733076344671411684763521855679757675643773624768379431300912472724266115176248502268803323517586450248637162565999) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((25547452837 : Int) * 1099511627776 - (102189811347 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082P08AtanUp - q11EdgeS005G022082P08AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt47 : ((122467377050347511982467758952260573065912250733076344671411684763521855679757675643773624768379431300912472724266115176248502268803323517586450248637162565999 : Int) * 1099511627776 + (1 : Int) * ((385 * 2 ^ 520 : Nat) : Int)) * (((385 * 2 ^ 520 : Nat) : Int) : Int) = (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759 : Int) * ((385 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanH0) + ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P08AtanUp - q11EdgeS005G022082P08AtanDown)) = N3.frac (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759) (((385 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082P08AtanSeries.lo = N3.frac (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a669e7d5e9050bf
  have hBridge52 : q11EdgeS005G022082P08AtanSeries.hi = N3.frac (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88f300b42ae75575
  have hInt53 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt54 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt55 : (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanH0) - ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanP6) / (13 : Rat))) = q11EdgeS005G022082P08AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt58 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt59 : (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759 : Int) * ((385 * 2 ^ 520 : Nat) : Int) = (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759 : Int) * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanH0) + ((q11EdgeS005G022082P08AtanDown * q11EdgeS005G022082P08AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P08AtanUp - q11EdgeS005G022082P08AtanDown)) = q11EdgeS005G022082P08AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_809829e5034f9cc7 : q11EdgeS005G022082P08AtanShifted.lo = N3.frac (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a389fd0c724b825b : q11EdgeS005G022082P08AtanShifted.hi = N3.frac (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanShifted_exact : atanS q11EdgeS005G022082P08AtanReduced = q11EdgeS005G022082P08AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P08AtanReduced q11EdgeS005G022082P08AtanRatio q11EdgeS005G022082P08AtanIndex q11EdgeS005G022082P08AtanSeries q11EdgeS005G022082P08AtanShifted
    q11EdgeS005G022082P08AtanIndex_exact q11EdgeS005G022082P08AtanRatio_exact q11EdgeS005G022082P08AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 3).lo = N3.frac (643501108793284386802) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 3).hi = N3.frac (643501108793284386803) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P08AtanSeries.lo = N3.frac (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1a669e7d5e9050bf
  have hBridge9 : q11EdgeS005G022082P08AtanSeries.hi = N3.frac (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759) (((385 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_88f300b42ae75575
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt12 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : ((643501108793284386802 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (122467377050339662407545219954856123951283117385447431622908437651128094948773246744867871634486819252927950690362111353861626351346936910935945711484662337169 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 3).lo + q11EdgeS005G022082P08AtanSeries.lo) = N3.frac (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((385 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 385 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 384)
  have hInt17 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((643501108793284386803 : Int) * ((385 * 2 ^ 520 : Nat) : Int) + (122467377051549385174339415961342487999382619760789554956337698656602631109213443763219234532125749150591917133162648544730243818618070988222976238480084283759 : Int) * 1000000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103 : Int) * 1000000000000000000000 * ((385 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 3).hi + q11EdgeS005G022082P08AtanSeries.hi) = N3.frac (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082P08AtanShifted.lo = N3.frac (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_809829e5034f9cc7
  have hBridge21 : q11EdgeS005G022082P08AtanShifted.hi = N3.frac (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a389fd0c724b825b
  have hInt22 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt23 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt24 : (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 3).lo + q11EdgeS005G022082P08AtanSeries.lo) = q11EdgeS005G022082P08AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt27 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt28 : (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 3).hi + q11EdgeS005G022082P08AtanSeries.hi) = q11EdgeS005G022082P08AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082P08AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_448ec8c0772e90cd : q11EdgeS005G022082P08AtanPositive.lo = N3.frac (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_0d31bc5962c2cf71 : q11EdgeS005G022082P08AtanPositive.hi = N3.frac (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082P08AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P08AtanPositive_exact : atanP q11EdgeS005G022082P08AtanMagnitude = q11EdgeS005G022082P08AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P08AtanMagnitude q11EdgeS005G022082P08AtanReduced q11EdgeS005G022082P08AtanShifted q11EdgeS005G022082P08AtanPositive
    q11EdgeS005G022082P08AtanReduced_exact q11EdgeS005G022082P08AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P08AtanMagnitude = N3.frac (1724293401322225246769) (1562385095287500000000) := by simp only [q11EdgeS005G022082P08AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 1562385095287500000000 < (1724293401322225246769 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G022082P08AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G022082P08AtanShifted.lo = N3.frac (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_809829e5034f9cc7
  have hBridge24 : q11EdgeS005G022082P08AtanShifted.hi = N3.frac (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a389fd0c724b825b
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt32 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt33 : ((157079632679489661923 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (92776972908415867239420451624332382613533348708067814103104282579377096767906116640985688990378481794094993836578597087478221595332072598272038360300893839326815653002199103 : Int) * 100000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377 : Int) * 100000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082P08AtanShifted.hi) = N3.frac (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt42 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt43 : ((314159265358979323847 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) - (92776972908300499086028072859601785459084503962511431778146089057805734992341099776757957289439019257502743091412975597695721613717578833160193676683743780530512809865789377 : Int) * 200000000000000000000) * (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) = (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983 : Int) * 200000000000000000000 * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082P08AtanShifted.lo) = N3.frac (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G022082P08AtanPositive.lo = N3.frac (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_448ec8c0772e90cd
  have hBridge46 : q11EdgeS005G022082P08AtanPositive.hi = N3.frac (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d31bc5962c2cf71
  have hInt47 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt48 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt49 : (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082P08AtanShifted.hi) = q11EdgeS005G022082P08AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt52 : (((36716461181640625 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt53 : (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) = (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082P08AtanShifted.lo) = q11EdgeS005G022082P08AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G022082P08AtanValue_exact : atanI q11EdgeS005G022082P08AtanArgument = q11EdgeS005G022082P08AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P08AtanArgument q11EdgeS005G022082P08AtanMagnitude q11EdgeS005G022082P08AtanPositive q11EdgeS005G022082P08AtanValue
    q11EdgeS005G022082P08AtanMagnitude_exact q11EdgeS005G022082P08AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P08AtanArgument = N3.frac (-1724293401322225246769) (1562385095287500000000) := by simp only [q11EdgeS005G022082P08AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1724293401322225246769 : Int) * 1 < (0 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P08AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P08AtanPositive.lo = N3.frac (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_448ec8c0772e90cd
  have hBridge10 : q11EdgeS005G022082P08AtanPositive.hi = N3.frac (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_0d31bc5962c2cf71
  have hBridge11 : (-q11EdgeS005G022082P08AtanPositive.hi) = N3.frac (-105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt13 : (-917674787695 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) ≤ (-105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 86878075665991466004799640352410566743257184977013287499504416788316699009055786355553072543313388426917575496534698241393694565644868600176693647600918577969120717614088192 rfl
  have hInt14 : (-105183479899054175529755632848361798405845452267221270442311873738387616126512225714238206139017490436078754999632009622728723350410584133561249636471552355439816348209233983 : Int) * 1099511627776 < ((-917674787695 : Int)+1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 39147462738009995990708162975452000617083533795644706895602300883384452152524184007452826011233921623391561842376364492461169811371719032376454664590057422030879282385911807 rfl
  have hBridge15 : (rdn (-q11EdgeS005G022082P08AtanPositive.hi)) = N3.frac (-917674787695) 1099511627776 := root129_rdn_cert (-917674787695 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G022082P08AtanPositive.lo) = N3.frac (-105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377) (((36716461181640625 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((36716461181640625 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 36716461181640625 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 36716461181640624)
  have hInt18 : ((-917674787693 : Int)-1) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) < (-105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 87701164084788360410619095377933895875960145370867399374238615810609180537623271076101988061013924841209077104154162728743160229929700722154048224694300183393002998042984447 rfl
  have hInt19 : (-105183479898938807375733126391611193941419068505025575280551976622952964378971675261651968682270128047671474761693651582694677682101535054780130630969319358480747763511869377 : Int) * 1099511627776 ≤ (-917674787693 : Int) * ((36716461181640625 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 38324374319213101584888707949928671484380573401790595020868101861091970623956699286903910493533385209100060234756900005111704147086886910399100087496675816606997001957015552 rfl
  have hBridge20 : (rup (-q11EdgeS005G022082P08AtanPositive.lo)) = N3.frac (-917674787693) 1099511627776 := root129_rup_cert (-917674787693 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G022082P08AtanValue.lo = N3.frac (-917674787695) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G022082P08AtanValue.hi = N3.frac (-917674787693) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-917674787695 : Int) * 1099511627776 = (-917674787695 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G022082P08AtanPositive.hi)) = q11EdgeS005G022082P08AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-917674787693 : Int) * 1099511627776 = (-917674787693 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G022082P08AtanPositive.lo)) = q11EdgeS005G022082P08AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G022082P08 : EV := ⟨⟨((-6229073647 : Rat) / 549755813888), ((-6229073645 : Rat) / 549755813888)⟩, ⟨((140512467937 : Rat) / 549755813888), ((562049871751 : Rat) / 2199023255552)⟩, ⟨((-917674787695 : Rat) / 1099511627776), ((-917674787693 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082P08AtU_exact : edge q11EdgeS005G022082P08U q11EdgeS005G022082Y = q11EdgeS005G022082P08 := by
  refine q11Edge082_exact q11EdgeS005G022082P08U q11EdgeS005G022082Y q11EdgeS005G022082P08LogArgument q11EdgeS005G022082P08AtanArgument q11EdgeS005G022082P08LogValue q11EdgeS005G022082P08AtanValue q11EdgeS005G022082P08
    q11EdgeS005G022082P08LogArgument_exact q11EdgeS005G022082P08AtanArgument_exact q11EdgeS005G022082P08LogValue_exact q11EdgeS005G022082P08AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P08U = N3.frac (-1724293401322225246769) (1802050350894318845000) := by simp only [q11EdgeS005G022082P08U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1802050350894318845000 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1724293401322225246769 : Int) * 1 < (0 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge19 : q11EdgeS005G022082P08U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P08LogValue.lo = N3.frac (140512467937) (274877906944) := by simp only [q11EdgeS005G022082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P08LogValue.hi = N3.frac (562049871751) (1099511627776) := by simp only [q11EdgeS005G022082P08LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (140512467937 : Int) * (549755813888 : Int) = (140512467937 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.lo) = N3.frac (140512467937) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (562049871751 : Int) * (2199023255552 : Int) = (562049871751 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.hi) = N3.frac (562049871751) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P08AtanValue.lo = N3.frac (-917674787695) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P08AtanValue.hi = N3.frac (-917674787693) (1099511627776) := by simp only [q11EdgeS005G022082P08AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((562049871751 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1636973383801 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.hi) - (1 : Rat)) = N3.frac (-1636973383801) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1724293401322225246769 : Int) * (-1636973383801 : Int) * (3962750629292248981233404477440000 : Int) = (2822622403828178749750562172188969 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.hi) - (1 : Rat))) = N3.frac (2822622403828178749750562172188969) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (-917674787695 : Int) * (12383595716538278066354388992 : Int) = (-8961008816348680671795703125 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.lo) = N3.frac (-8961008816348680671795703125) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2822622403828178749750562172188969 : Int) * 12383595716538278066354388992 + (-8961008816348680671795703125 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (-44900417403399065224062827811031 : Int) * 3962750629292248981233404477440000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.lo)) = N3.frac (-44900417403399065224062827811031) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((140512467937 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-409243345951 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.lo) - (1 : Rat)) = N3.frac (-409243345951) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1724293401322225246769 : Int) * (-409243345951 : Int) * (990687657323062245308351119360000 : Int) = (705655600958337907488632211982319 : Int) * 1802050350894318845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.lo) - (1 : Rat))) = N3.frac (705655600958337907488632211982319) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (-917674787693 : Int) * (12383595716538278066354388992 : Int) = (-8961008816329150858104609375 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.hi) = N3.frac (-8961008816329150858104609375) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (990687657323062245308351119360000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((705655600958337907488632211982319 : Int) * 12383595716538278066354388992 + (-8961008816329150858104609375 : Int) * 990687657323062245308351119360000) * (990687657323062245308351119360000 : Int) = (-11225104347994161159736538017681 : Int) * 990687657323062245308351119360000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.hi)) = N3.frac (-11225104347994161159736538017681) (990687657323062245308351119360000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt79 : (-12458147294 : Int) * 3962750629292248981233404477440000 ≤ (-44900417403399065224062827811031 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-44900417403399065224062827811031 : Int) * 1099511627776 < ((-12458147294 : Int)+1) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.lo))) = N3.frac (-12458147294) 1099511627776 := root129_rdn_cert (-12458147294 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (990687657323062245308351119360000 : Nat) := by decide +kernel
  have hInt83 : ((-12458147290 : Int)-1) * 990687657323062245308351119360000 < (-11225104347994161159736538017681 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-11225104347994161159736538017681 : Int) * 1099511627776 ≤ (-12458147290 : Int) * 990687657323062245308351119360000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.hi))) = N3.frac (-12458147290) 1099511627776 := root129_rup_cert (-12458147290 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P08.g.lo = N3.frac (-6229073647) (549755813888) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-12458147294 : Int) * 549755813888 = (-6229073647 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.lo))) = q11EdgeS005G022082P08.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P08.g.hi = N3.frac (-6229073645) (549755813888) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-12458147290 : Int) * 549755813888 = (-6229073645 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P08U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P08AtanValue.hi))) = q11EdgeS005G022082P08.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P08.l.lo = N3.frac (140512467937) (549755813888) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (140512467937 : Int) * 549755813888 = (140512467937 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.lo) = q11EdgeS005G022082P08.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P08.l.hi = N3.frac (562049871751) (2199023255552) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (562049871751 : Int) * 2199023255552 = (562049871751 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P08LogValue.hi) = q11EdgeS005G022082P08.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P08.a.lo = N3.frac (-917674787695) (1099511627776) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-917674787695 : Int) * 1099511627776 = (-917674787695 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P08AtanValue.lo = q11EdgeS005G022082P08.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P08.a.hi = N3.frac (-917674787693) (1099511627776) := by simp only [q11EdgeS005G022082P08, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-917674787693 : Int) * 1099511627776 = (-917674787693 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P08AtanValue.hi = q11EdgeS005G022082P08.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P08_exact : edge (q11EdgeS005G022082X - pinnedEdge 8) q11EdgeS005G022082Y = q11EdgeS005G022082P08 := by
  rw [q11EdgeS005G022082P08U_exact]
  exact q11EdgeS005G022082P08AtU_exact

end Li2Lean.P0.Q11Data
end
