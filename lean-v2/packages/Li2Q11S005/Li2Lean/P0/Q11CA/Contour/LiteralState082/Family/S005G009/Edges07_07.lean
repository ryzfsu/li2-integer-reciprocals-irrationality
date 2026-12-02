/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G009.Coordinates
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

def q11EdgeS005G009082P07U : Rat := ((-1917159643825107533 : Rat) / 21082149089417430625)
def q11EdgeS005G009082P07LogArgument : Rat := ((583216360253368136033542247941513346089 : Rat) / 444457010228424199262303149576687890625)
def q11EdgeS005G009082P07AtanArgument : Rat := ((-1917159643825107533 : Rat) / 24073654877343750000)
theorem q11EdgeS005G009082P07U_exact : q11EdgeS005G009082X - pinnedEdge 7 = q11EdgeS005G009082P07U := by
  have hBridge1 : q11EdgeS005G009082X = N3.frac (174402064654156015361) (168657192715339445000) := by simp only [q11EdgeS005G009082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 7 = N3.frac (36) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (168657192715339445000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((174402064654156015361 : Int) * 32 - (36 : Int) * 168657192715339445000) * (21082149089417430625 : Int) = (-1917159643825107533 : Int) * 168657192715339445000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082X - pinnedEdge 7) = N3.frac (-1917159643825107533) (21082149089417430625) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G009082P07U = N3.frac (-1917159643825107533) (21082149089417430625) := by simp only [q11EdgeS005G009082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-1917159643825107533 : Int) * 21082149089417430625 = (-1917159643825107533 : Int) * 21082149089417430625 := by decide +kernel
  have hBridge12 : (q11EdgeS005G009082X - pinnedEdge 7) = q11EdgeS005G009082P07U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G009082P07LogArgument_exact : q11EdgeS005G009082P07U ^ 2 + q11EdgeS005G009082Y ^ 2 = q11EdgeS005G009082P07LogArgument := by
  have hBridge1 : q11EdgeS005G009082P07U = N3.frac (-1917159643825107533) (21082149089417430625) := by simp only [q11EdgeS005G009082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-1917159643825107533 : Int) * (-1917159643825107533 : Int) * (444457010228424199262303149576687890625 : Int) = (3675501099911613176486583879013346089 : Int) * 21082149089417430625 * 21082149089417430625 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07U * q11EdgeS005G009082P07U) = N3.frac (3675501099911613176486583879013346089) (444457010228424199262303149576687890625) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07U ^ 2) = (q11EdgeS005G009082P07U * q11EdgeS005G009082P07U) := pow_two q11EdgeS005G009082P07U
  have hBridge8 : (q11EdgeS005G009082P07U ^ 2) = N3.frac (3675501099911613176486583879013346089) (444457010228424199262303149576687890625) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (38517847803750000 : Int) * (38517847803750000 : Int) * (1137809946184765950111496062916321 : Int) = (1483624599432848698514062500000000 : Int) * 33731438543067889 * 33731438543067889 := by decide +kernel
  have hBridge14 : (q11EdgeS005G009082Y * q11EdgeS005G009082Y) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G009082Y ^ 2) = (q11EdgeS005G009082Y * q11EdgeS005G009082Y) := pow_two q11EdgeS005G009082Y
  have hBridge16 : (q11EdgeS005G009082Y ^ 2) = N3.frac (1483624599432848698514062500000000) (1137809946184765950111496062916321) := hBridge15.trans hBridge14
  have hInt17 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1137809946184765950111496062916321 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((3675501099911613176486583879013346089 : Int) * 1137809946184765950111496062916321 + (1483624599432848698514062500000000 : Int) * 444457010228424199262303149576687890625) * (444457010228424199262303149576687890625 : Int) = (583216360253368136033542247941513346089 : Int) * 444457010228424199262303149576687890625 * 1137809946184765950111496062916321 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G009082P07U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G009082P07LogArgument = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := by simp only [q11EdgeS005G009082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (583216360253368136033542247941513346089 : Int) * 444457010228424199262303149576687890625 = (583216360253368136033542247941513346089 : Int) * 444457010228424199262303149576687890625 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G009082P07U ^ 2) + (q11EdgeS005G009082Y ^ 2)) = q11EdgeS005G009082P07LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G009082P07AtanArgument_exact : q11EdgeS005G009082P07U / q11EdgeS005G009082Y = q11EdgeS005G009082P07AtanArgument := by
  have hBridge1 : q11EdgeS005G009082P07U = N3.frac (-1917159643825107533) (21082149089417430625) := by simp only [q11EdgeS005G009082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (38517847803750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-1917159643825107533 : Int) * 33731438543067889 * (24073654877343750000 : Int) = (-1917159643825107533 : Int) * 21082149089417430625 * (38517847803750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P07U / q11EdgeS005G009082Y) = N3.frac (-1917159643825107533) (24073654877343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G009082P07AtanArgument = N3.frac (-1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-1917159643825107533 : Int) * 24073654877343750000 = (-1917159643825107533 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P07U / q11EdgeS005G009082Y) = q11EdgeS005G009082P07AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G009082P07LogK : Int := 0
def q11EdgeS005G009082P07LogDown : Rat := ((1442778839911 : Rat) / 1099511627776)
def q11EdgeS005G009082P07LogUp : Rat := ((180347354989 : Rat) / 137438953472)
def q11EdgeS005G009082P07LogY : Rat := ((343267212135 : Rat) / 2542290467687)
theorem q11EdgeS005G009082P07LogK_exact : logRed q11EdgeS005G009082P07LogArgument = q11EdgeS005G009082P07LogK := by
  have hBridge1 : q11EdgeS005G009082P07LogArgument = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := by simp only [q11EdgeS005G009082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (444457010228424199262303149576687890625 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (204957726572736313290535000735994904934 : Int) * 583216360253368136033542247941513346089 + (-268945469520488947860424590578591957397 : Int) * 444457010228424199262303149576687890625 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G009082P07LogArgument.num = (583216360253368136033542247941513346089 : Int) ∧ q11EdgeS005G009082P07LogArgument.den = (444457010228424199262303149576687890625 : Nat) := N3.canonical hInt2 (204957726572736313290535000735994904934) (-268945469520488947860424590578591957397) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 128 ≤ 583216360253368136033542247941513346089 := by decide +kernel
  have hInt6 : (583216360253368136033542247941513346089 : Nat) < 2 ^ (128 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 583216360253368136033542247941513346089 = 128 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 128 ≤ 444457010228424199262303149576687890625 := by decide +kernel
  have hInt9 : (444457010228424199262303149576687890625 : Nat) < 2 ^ (128 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 444457010228424199262303149576687890625 = 128 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (583216360253368136033542247941513346089 : Int) * 1 * (444457010228424199262303149576687890625 : Int) = (583216360253368136033542247941513346089 : Int) * 444457010228424199262303149576687890625 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P07LogArgument / pow2z (0 : Int)) = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (444457010228424199262303149576687890625 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (583216360253368136033542247941513346089 : Int) * 3 ≤ (4 : Int) * 444457010228424199262303149576687890625 := by decide +kernel
  have hBridge42 : (q11EdgeS005G009082P07LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (444457010228424199262303149576687890625 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 444457010228424199262303149576687890625 ≤ (583216360253368136033542247941513346089 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G009082P07LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (128 : Int) - 128 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G009082P07LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G009082P07LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 583216360253368136033542247941513346089 : Int) - (Nat.log2 444457010228424199262303149576687890625 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G009082P07LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G009082P07LogDown_exact : rdn (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK) = q11EdgeS005G009082P07LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogArgument = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := by simp only [q11EdgeS005G009082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (583216360253368136033542247941513346089 : Int) * 1 * (444457010228424199262303149576687890625 : Int) = (583216360253368136033542247941513346089 : Int) * 444457010228424199262303149576687890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK) = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (444457010228424199262303149576687890625 : Nat) := by decide +kernel
  have hInt17 : (1442778839911 : Int) * 444457010228424199262303149576687890625 ≤ (583216360253368136033542247941513346089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (583216360253368136033542247941513346089 : Int) * 1099511627776 < ((1442778839911 : Int)+1) * 444457010228424199262303149576687890625 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK)) = N3.frac (1442778839911) 1099511627776 := root129_rdn_cert (1442778839911 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P07LogDown = N3.frac (1442778839911) (1099511627776) := by simp only [q11EdgeS005G009082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1442778839911 : Int) * 1099511627776 = (1442778839911 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK)) = q11EdgeS005G009082P07LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P07LogUp_exact : rup (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK) = q11EdgeS005G009082P07LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G009082P07LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G009082P07LogK]
  have hBridge8 : pow2z q11EdgeS005G009082P07LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogArgument = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := by simp only [q11EdgeS005G009082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (444457010228424199262303149576687890625 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (583216360253368136033542247941513346089 : Int) * 1 * (444457010228424199262303149576687890625 : Int) = (583216360253368136033542247941513346089 : Int) * 444457010228424199262303149576687890625 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK) = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (444457010228424199262303149576687890625 : Nat) := by decide +kernel
  have hInt17 : ((1442778839912 : Int)-1) * 444457010228424199262303149576687890625 < (583216360253368136033542247941513346089 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (583216360253368136033542247941513346089 : Int) * 1099511627776 ≤ (1442778839912 : Int) * 444457010228424199262303149576687890625 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK)) = N3.frac (1442778839912) 1099511627776 := root129_rup_cert (1442778839912 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G009082P07LogUp = N3.frac (180347354989) (137438953472) := by simp only [q11EdgeS005G009082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1442778839912 : Int) * 137438953472 = (180347354989 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G009082P07LogArgument / pow2z q11EdgeS005G009082P07LogK)) = q11EdgeS005G009082P07LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G009082P07LogY_exact : logCoordinate q11EdgeS005G009082P07LogDown = q11EdgeS005G009082P07LogY := by
  have hBridge1 : q11EdgeS005G009082P07LogDown = N3.frac (1442778839911) (1099511627776) := by simp only [q11EdgeS005G009082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1442778839911 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (343267212135 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G009082P07LogDown - (1 : Rat)) = N3.frac (343267212135) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1442778839911 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2542290467687 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G009082P07LogDown + (1 : Rat)) = N3.frac (2542290467687) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (343267212135 : Int) * 1099511627776 * (2542290467687 : Int) = (343267212135 : Int) * 1099511627776 * (2542290467687 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G009082P07LogDown - (1 : Rat)) / (q11EdgeS005G009082P07LogDown + (1 : Rat))) = N3.frac (343267212135) (2542290467687) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G009082P07LogDown = ((q11EdgeS005G009082P07LogDown - (1 : Rat)) / (q11EdgeS005G009082P07LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G009082P07LogDown = N3.frac (343267212135) (2542290467687) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (343267212135 : Int) * 2542290467687 = (343267212135 : Int) * 2542290467687 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G009082P07LogDown = q11EdgeS005G009082P07LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G009082P07LogH0 : Rat := ((873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148 : Rat) / 868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373)
def q11EdgeS005G009082P07LogH1 : Rat := ((135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197 : Rat) / 403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351)
def q11EdgeS005G009082P07LogH2 : Rat := ((21064010535004077353620695413958172207136786885546690853239654600752871055968 : Rat) / 103946948356961800263882592763732947737500491606873045297508900372416187680465)
def q11EdgeS005G009082P07LogH3 : Rat := ((466121224255351450399359802414119477886537857501271 : Rat) / 3216558108175632671604897898481458278470018845453997)
def q11EdgeS005G009082P07LogH4 : Rat := ((72156140453356452923753684 : Rat) / 639860841387126333921866931)
def q11EdgeS005G009082P07LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P07LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P07LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P07LogP1 : Rat := ((117832378926935091258225 : Rat) / 6463240822092185191129969)
def q11EdgeS005G009082P07LogP2 : Rat := ((13884469523580816968415991023993908813630150625 : Rat) / 41773481924358865864998674006252704915195049940961)
def q11EdgeS005G009082P07LogP3 : Rat := ((1636040074102056763483635480783534560375395792420729063327727520140625 : Rat) / 269992073654446234451643098087618046071429848329540377396127013954327760209)
def q11EdgeS005G009082P07LogP4 : Rat := ((192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625 : Rat) / 1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521)
def q11EdgeS005G009082P07LogP5 : Rat := ((22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625 : Rat) / 11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849)
def q11EdgeS005G009082P07LogP6 : Rat := ((2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625 : Rat) / 72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681)
theorem q11EdgeS005G009082P07LogH6_exact : hsum (q11EdgeS005G009082P07LogY ^ 2) 6 0 = q11EdgeS005G009082P07LogH6 := by
  have hBridge1 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge8 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G009082P07LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G009082P07LogH5_exact : hsum (q11EdgeS005G009082P07LogY ^ 2) 5 1 = q11EdgeS005G009082P07LogH5 := by
  have hBridge1 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge8 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P07LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P07LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117832378926935091258225 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 6463240822092185191129969 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH6)) = q11EdgeS005G009082P07LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 5 0 q11EdgeS005G009082P07LogH6 q11EdgeS005G009082P07LogH5 q11EdgeS005G009082P07LogH6_exact hBridge32
theorem q11EdgeS005G009082P07LogH4_exact : hsum (q11EdgeS005G009082P07LogY ^ 2) 4 2 = q11EdgeS005G009082P07LogH4 := by
  have hBridge1 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge8 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogH4 = N3.frac (72156140453356452923753684) (639860841387126333921866931) := by simp only [q11EdgeS005G009082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P07LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P07LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (71095649043014037102429659 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117832378926935091258225 : Int) * (1 : Int) * (71095649043014037102429659 : Int) = (117832378926935091258225 : Int) * 6463240822092185191129969 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH5) = N3.frac (117832378926935091258225) (71095649043014037102429659) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (71095649043014037102429659 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (639860841387126333921866931 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 71095649043014037102429659 + (117832378926935091258225 : Int) * 9) * (639860841387126333921866931 : Int) = (72156140453356452923753684 : Int) * 9 * 71095649043014037102429659 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH5)) = N3.frac (72156140453356452923753684) (639860841387126333921866931) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (639860841387126333921866931 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (639860841387126333921866931 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (72156140453356452923753684 : Int) * 639860841387126333921866931 = (72156140453356452923753684 : Int) * 639860841387126333921866931 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH5)) = q11EdgeS005G009082P07LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 4 1 q11EdgeS005G009082P07LogH5 q11EdgeS005G009082P07LogH4 q11EdgeS005G009082P07LogH5_exact hBridge32
theorem q11EdgeS005G009082P07LogH3_exact : hsum (q11EdgeS005G009082P07LogY ^ 2) 3 3 = q11EdgeS005G009082P07LogH3 := by
  have hBridge1 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge8 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogH3 = N3.frac (466121224255351450399359802414119477886537857501271) (3216558108175632671604897898481458278470018845453997) := by simp only [q11EdgeS005G009082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P07LogH4 = N3.frac (72156140453356452923753684) (639860841387126333921866931) := by simp only [q11EdgeS005G009082P07LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (639860841387126333921866931 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (459508301167947524514985414068779754067145549350571 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117832378926935091258225 : Int) * (72156140453356452923753684 : Int) * (459508301167947524514985414068779754067145549350571 : Int) = (944703298200560840624912620762817688484615450100 : Int) * 6463240822092185191129969 * 639860841387126333921866931 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH4) = N3.frac (944703298200560840624912620762817688484615450100) (459508301167947524514985414068779754067145549350571) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (459508301167947524514985414068779754067145549350571 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (3216558108175632671604897898481458278470018845453997 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 459508301167947524514985414068779754067145549350571 + (944703298200560840624912620762817688484615450100 : Int) * 7) * (3216558108175632671604897898481458278470018845453997 : Int) = (466121224255351450399359802414119477886537857501271 : Int) * 7 * 459508301167947524514985414068779754067145549350571 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH4)) = N3.frac (466121224255351450399359802414119477886537857501271) (3216558108175632671604897898481458278470018845453997) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (3216558108175632671604897898481458278470018845453997 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3216558108175632671604897898481458278470018845453997 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (466121224255351450399359802414119477886537857501271 : Int) * 3216558108175632671604897898481458278470018845453997 = (466121224255351450399359802414119477886537857501271 : Int) * 3216558108175632671604897898481458278470018845453997 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH4)) = q11EdgeS005G009082P07LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 3 2 q11EdgeS005G009082P07LogH4 q11EdgeS005G009082P07LogH3 q11EdgeS005G009082P07LogH4_exact hBridge32
theorem q11EdgeS005G009082P07LogH2_exact : hsum (q11EdgeS005G009082P07LogY ^ 2) 2 4 = q11EdgeS005G009082P07LogH2 := by
  have hBridge1 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge8 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogH2 = N3.frac (21064010535004077353620695413958172207136786885546690853239654600752871055968) (103946948356961800263882592763732947737500491606873045297508900372416187680465) := by simp only [q11EdgeS005G009082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P07LogH3 = N3.frac (466121224255351450399359802414119477886537857501271) (3216558108175632671604897898481458278470018845453997) := by simp only [q11EdgeS005G009082P07LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3216558108175632671604897898481458278470018845453997 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20789389671392360052776518552746589547500098321374609059501780074483237536093 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117832378926935091258225 : Int) * (466121224255351450399359802414119477886537857501271 : Int) * (20789389671392360052776518552746589547500098321374609059501780074483237536093 : Int) = (54924172722343460168835372242316531927337712834416358747574905253926703975 : Int) * 6463240822092185191129969 * 3216558108175632671604897898481458278470018845453997 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH3) = N3.frac (54924172722343460168835372242316531927337712834416358747574905253926703975) (20789389671392360052776518552746589547500098321374609059501780074483237536093) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20789389671392360052776518552746589547500098321374609059501780074483237536093 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (103946948356961800263882592763732947737500491606873045297508900372416187680465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20789389671392360052776518552746589547500098321374609059501780074483237536093 + (54924172722343460168835372242316531927337712834416358747574905253926703975 : Int) * 5) * (103946948356961800263882592763732947737500491606873045297508900372416187680465 : Int) = (21064010535004077353620695413958172207136786885546690853239654600752871055968 : Int) * 5 * 20789389671392360052776518552746589547500098321374609059501780074483237536093 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH3)) = N3.frac (21064010535004077353620695413958172207136786885546690853239654600752871055968) (103946948356961800263882592763732947737500491606873045297508900372416187680465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (103946948356961800263882592763732947737500491606873045297508900372416187680465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (103946948356961800263882592763732947737500491606873045297508900372416187680465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (21064010535004077353620695413958172207136786885546690853239654600752871055968 : Int) * 103946948356961800263882592763732947737500491606873045297508900372416187680465 = (21064010535004077353620695413958172207136786885546690853239654600752871055968 : Int) * 103946948356961800263882592763732947737500491606873045297508900372416187680465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH3)) = q11EdgeS005G009082P07LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 2 3 q11EdgeS005G009082P07LogH3 q11EdgeS005G009082P07LogH2 q11EdgeS005G009082P07LogH3_exact hBridge32
theorem q11EdgeS005G009082P07LogH1_exact : hsum (q11EdgeS005G009082P07LogY ^ 2) 1 5 = q11EdgeS005G009082P07LogH1 := by
  have hBridge1 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge8 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogH1 = N3.frac (135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197) (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351) := by simp only [q11EdgeS005G009082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P07LogH2 = N3.frac (21064010535004077353620695413958172207136786885546690853239654600752871055968) (103946948356961800263882592763732947737500491606873045297508900372416187680465) := by simp only [q11EdgeS005G009082P07LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (103946948356961800263882592763732947737500491606873045297508900372416187680465 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (134366831990524740932359977286759284871480442791538870060836669956497499923859594321509614498091471117 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117832378926935091258225 : Int) * (21064010535004077353620695413958172207136786885546690853239654600752871055968 : Int) * (134366831990524740932359977286759284871480442791538870060836669956497499923859594321509614498091471117 : Int) = (496404494216310640360258139638250436271948253657707566531560553964442502917464308391674860303067360 : Int) * 6463240822092185191129969 * 103946948356961800263882592763732947737500491606873045297508900372416187680465 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH2) = N3.frac (496404494216310640360258139638250436271948253657707566531560553964442502917464308391674860303067360) (134366831990524740932359977286759284871480442791538870060836669956497499923859594321509614498091471117) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (134366831990524740932359977286759284871480442791538870060836669956497499923859594321509614498091471117 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 134366831990524740932359977286759284871480442791538870060836669956497499923859594321509614498091471117 + (496404494216310640360258139638250436271948253657707566531560553964442502917464308391674860303067360 : Int) * 3) * (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 : Int) = (135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197 : Int) * 3 * 134366831990524740932359977286759284871480442791538870060836669956497499923859594321509614498091471117 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH2)) = N3.frac (135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197) (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197 : Int) * 403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 = (135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197 : Int) * 403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH2)) = q11EdgeS005G009082P07LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 1 4 q11EdgeS005G009082P07LogH2 q11EdgeS005G009082P07LogH1 q11EdgeS005G009082P07LogH2_exact hBridge32
theorem q11EdgeS005G009082P07LogH0_exact : hsum (q11EdgeS005G009082P07LogY ^ 2) 0 6 = q11EdgeS005G009082P07LogH0 := by
  have hBridge1 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge6 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge8 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G009082P07LogH0 = N3.frac (873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148) (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373) := by simp only [q11EdgeS005G009082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G009082P07LogH1 = N3.frac (135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197) (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351) := by simp only [q11EdgeS005G009082P07LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (117832378926935091258225 : Int) * (135856045473173672853440751705674036180296287552511992760431351618390827432611987246684639079000673197 : Int) * (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) = (5336080343236641662657591034368577431323151453067399227529096869392775057326929960018327939577691655391386197032468254431775 : Int) * 6463240822092185191129969 * 403100495971574222797079931860277854614441328374616610182510009869492499771578782964528843494274413351 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH1) = N3.frac (5336080343236641662657591034368577431323151453067399227529096869392775057326929960018327939577691655391386197032468254431775) (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 + (5336080343236641662657591034368577431323151453067399227529096869392775057326929960018327939577691655391386197032468254431775 : Int) * 1) * (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) = (873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148 : Int) * 1 * 868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH1)) = N3.frac (873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148) (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148 : Int) * 868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 = (873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148 : Int) * 868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G009082P07LogY ^ 2) * q11EdgeS005G009082P07LogH1)) = q11EdgeS005G009082P07LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 0 5 q11EdgeS005G009082P07LogH1 q11EdgeS005G009082P07LogH0 q11EdgeS005G009082P07LogH1_exact hBridge32
theorem q11EdgeS005G009082P07LogP0_exact : (q11EdgeS005G009082P07LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P07LogP0 := by
  have hBridge1 : q11EdgeS005G009082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P07LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G009082P07LogP1_exact : (q11EdgeS005G009082P07LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P07LogP1 := by
  have hBridge1 : q11EdgeS005G009082P07LogP1 = N3.frac (117832378926935091258225) (6463240822092185191129969) := by simp only [q11EdgeS005G009082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P07LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P07LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge10 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (117832378926935091258225 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 1 * 6463240822092185191129969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogP0 * (q11EdgeS005G009082P07LogY ^ 2)) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (117832378926935091258225 : Int) * 6463240822092185191129969 = (117832378926935091258225 : Int) * 6463240822092185191129969 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P07LogP0 * (q11EdgeS005G009082P07LogY ^ 2)) = q11EdgeS005G009082P07LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 0 q11EdgeS005G009082P07LogP0 q11EdgeS005G009082P07LogP1 q11EdgeS005G009082P07LogP0_exact hBridge19
theorem q11EdgeS005G009082P07LogP2_exact : (q11EdgeS005G009082P07LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P07LogP2 := by
  have hBridge1 : q11EdgeS005G009082P07LogP2 = N3.frac (13884469523580816968415991023993908813630150625) (41773481924358865864998674006252704915195049940961) := by simp only [q11EdgeS005G009082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P07LogP1 = N3.frac (117832378926935091258225) (6463240822092185191129969) := by simp only [q11EdgeS005G009082P07LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge10 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge9.trans hBridge8
  have hInt11 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (41773481924358865864998674006252704915195049940961 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (117832378926935091258225 : Int) * (117832378926935091258225 : Int) * (41773481924358865864998674006252704915195049940961 : Int) = (13884469523580816968415991023993908813630150625 : Int) * 6463240822092185191129969 * 6463240822092185191129969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogP1 * (q11EdgeS005G009082P07LogY ^ 2)) = N3.frac (13884469523580816968415991023993908813630150625) (41773481924358865864998674006252704915195049940961) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (41773481924358865864998674006252704915195049940961 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (41773481924358865864998674006252704915195049940961 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13884469523580816968415991023993908813630150625 : Int) * 41773481924358865864998674006252704915195049940961 = (13884469523580816968415991023993908813630150625 : Int) * 41773481924358865864998674006252704915195049940961 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P07LogP1 * (q11EdgeS005G009082P07LogY ^ 2)) = q11EdgeS005G009082P07LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 1 q11EdgeS005G009082P07LogP1 q11EdgeS005G009082P07LogP2 q11EdgeS005G009082P07LogP1_exact hBridge19
theorem q11EdgeS005G009082P07LogP3_exact : (q11EdgeS005G009082P07LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P07LogP3 := by
  have hBridge1 : q11EdgeS005G009082P07LogP3 = N3.frac (1636040074102056763483635480783534560375395792420729063327727520140625) (269992073654446234451643098087618046071429848329540377396127013954327760209) := by simp only [q11EdgeS005G009082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P07LogP2 = N3.frac (13884469523580816968415991023993908813630150625) (41773481924358865864998674006252704915195049940961) := by simp only [q11EdgeS005G009082P07LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge10 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge9.trans hBridge8
  have hInt11 : (41773481924358865864998674006252704915195049940961 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (269992073654446234451643098087618046071429848329540377396127013954327760209 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13884469523580816968415991023993908813630150625 : Int) * (117832378926935091258225 : Int) * (269992073654446234451643098087618046071429848329540377396127013954327760209 : Int) = (1636040074102056763483635480783534560375395792420729063327727520140625 : Int) * 41773481924358865864998674006252704915195049940961 * 6463240822092185191129969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogP2 * (q11EdgeS005G009082P07LogY ^ 2)) = N3.frac (1636040074102056763483635480783534560375395792420729063327727520140625) (269992073654446234451643098087618046071429848329540377396127013954327760209) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (269992073654446234451643098087618046071429848329540377396127013954327760209 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (269992073654446234451643098087618046071429848329540377396127013954327760209 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1636040074102056763483635480783534560375395792420729063327727520140625 : Int) * 269992073654446234451643098087618046071429848329540377396127013954327760209 = (1636040074102056763483635480783534560375395792420729063327727520140625 : Int) * 269992073654446234451643098087618046071429848329540377396127013954327760209 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P07LogP2 * (q11EdgeS005G009082P07LogY ^ 2)) = q11EdgeS005G009082P07LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 2 q11EdgeS005G009082P07LogP2 q11EdgeS005G009082P07LogP3 q11EdgeS005G009082P07LogP2_exact hBridge19
theorem q11EdgeS005G009082P07LogP4_exact : (q11EdgeS005G009082P07LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P07LogP4 := by
  have hBridge1 : q11EdgeS005G009082P07LogP4 = N3.frac (192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625) (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521) := by simp only [q11EdgeS005G009082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P07LogP3 = N3.frac (1636040074102056763483635480783534560375395792420729063327727520140625) (269992073654446234451643098087618046071429848329540377396127013954327760209) := by simp only [q11EdgeS005G009082P07LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge10 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge9.trans hBridge8
  have hInt11 : (269992073654446234451643098087618046071429848329540377396127013954327760209 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1636040074102056763483635480783534560375395792420729063327727520140625 : Int) * (117832378926935091258225 : Int) * (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 : Int) = (192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625 : Int) * 269992073654446234451643098087618046071429848329540377396127013954327760209 * 6463240822092185191129969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogP3 * (q11EdgeS005G009082P07LogY ^ 2)) = N3.frac (192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625) (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625 : Int) * 1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 = (192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625 : Int) * 1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P07LogP3 * (q11EdgeS005G009082P07LogY ^ 2)) = q11EdgeS005G009082P07LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 3 q11EdgeS005G009082P07LogP3 q11EdgeS005G009082P07LogP4 q11EdgeS005G009082P07LogP3_exact hBridge19
theorem q11EdgeS005G009082P07LogP5_exact : (q11EdgeS005G009082P07LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P07LogP5 := by
  have hBridge1 : q11EdgeS005G009082P07LogP5 = N3.frac (22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625) (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849) := by simp only [q11EdgeS005G009082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P07LogP4 = N3.frac (192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625) (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521) := by simp only [q11EdgeS005G009082P07LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge10 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge9.trans hBridge8
  have hInt11 : (1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (192778493951244518522163510267769919635693589960669586887080910134087372238807006060187890625 : Int) * (117832378926935091258225 : Int) * (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 : Int) = (22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625 : Int) * 1745023792084736895225454250477393310019226529760245065725151557876590908102072653526098889585603521 * 6463240822092185191129969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogP4 * (q11EdgeS005G009082P07LogY ^ 2)) = N3.frac (22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625) (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625 : Int) * 11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 = (22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625 : Int) * 11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P07LogP4 * (q11EdgeS005G009082P07LogY ^ 2)) = q11EdgeS005G009082P07LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 4 q11EdgeS005G009082P07LogP4 q11EdgeS005G009082P07LogP5 q11EdgeS005G009082P07LogP4_exact hBridge19
theorem q11EdgeS005G009082P07LogP6_exact : (q11EdgeS005G009082P07LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P07LogP6 := by
  have hBridge1 : q11EdgeS005G009082P07LogP6 = N3.frac (2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625) (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681) := by simp only [q11EdgeS005G009082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G009082P07LogP5 = N3.frac (22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625) (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849) := by simp only [q11EdgeS005G009082P07LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge8 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge10 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge9.trans hBridge8
  have hInt11 : (11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (22715548548226908560251586059831681089863086647891836051419288329206468164089382014636507869351409263474439931640625 : Int) * (117832378926935091258225 : Int) * (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 : Int) = (2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625 : Int) * 11278509008524177336150367561283468087143543918958354723946976809441967936253399827197660244374841870761604580014208815020849 * 6463240822092185191129969 := by decide +kernel
  have hBridge15 : (q11EdgeS005G009082P07LogP5 * (q11EdgeS005G009082P07LogY ^ 2)) = N3.frac (2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625) (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625 : Int) * 72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 = (2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625 : Int) * 72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G009082P07LogP5 * (q11EdgeS005G009082P07LogY ^ 2)) = q11EdgeS005G009082P07LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07LogY ^ 2) 5 q11EdgeS005G009082P07LogP5 q11EdgeS005G009082P07LogP6 q11EdgeS005G009082P07LogP5_exact hBridge19
def q11EdgeS005G009082P07LogPositive : QI := ⟨((74685673523 : Rat) / 274877906944), ((74685673529 : Rat) / 274877906944)⟩
theorem q11EdgeS005G009082P07LogPositive_exact : logPos q11EdgeS005G009082P07LogArgument q11EdgeS005G009082P07LogK = q11EdgeS005G009082P07LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G009082P07LogArgument q11EdgeS005G009082P07LogK q11EdgeS005G009082P07LogDown q11EdgeS005G009082P07LogUp q11EdgeS005G009082P07LogY q11EdgeS005G009082P07LogH0 q11EdgeS005G009082P07LogP6 q11EdgeS005G009082P07LogPositive
    q11EdgeS005G009082P07LogDown_exact q11EdgeS005G009082P07LogUp_exact q11EdgeS005G009082P07LogY_exact q11EdgeS005G009082P07LogH0_exact q11EdgeS005G009082P07LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P07LogDown = N3.frac (1442778839911) (1099511627776) := by simp only [q11EdgeS005G009082P07LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P07LogUp = N3.frac (180347354989) (137438953472) := by simp only [q11EdgeS005G009082P07LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P07LogY = N3.frac (343267212135) (2542290467687) := by simp only [q11EdgeS005G009082P07LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G009082P07LogH0 = N3.frac (873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148) (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373) := by simp only [q11EdgeS005G009082P07LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G009082P07LogP6 = N3.frac (2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625) (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681) := by simp only [q11EdgeS005G009082P07LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1442778839911 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G009082P07LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (2542290467687 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 2542290467687 ≤ (343267212135 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G009082P07LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (343267212135 : Int) * (873781273999598296546235893253195620141376033212860712971446311196424306148838716654238166756440515704034938858126547011037148 : Int) * (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 : Int) = (299940461941610668365321394205095916205722605483683863969776807103226207952263604633651530234796571381685760232464280081512738868881390980 : Int) * 2542290467687 * 868445193656361654883578302218827042710052881759793313743917214327031531091511786694219838816862824048643552661094078756605373 := by decide +kernel
  have hBridge21 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0) = N3.frac (299940461941610668365321394205095916205722605483683863969776807103226207952263604633651530234796571381685760232464280081512738868881390980) (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (299940461941610668365321394205095916205722605483683863969776807103226207952263604633651530234796571381685760232464280081512738868881390980 : Int) * (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 : Int) = (599880923883221336730642788410191832411445210967367727939553614206452415904527209267303060469593142763371520464928560163025477737762781960 : Int) * 1 * 2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) = N3.frac (599880923883221336730642788410191832411445210967367727939553614206452415904527209267303060469593142763371520464928560163025477737762781960) (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (185322093674824402905367481878682723867971624398510009148145275638647092637342509348240524540837870620991308076538532242885588692722966178127554447855685207195847 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (343267212135 : Int) * (2676627124067863385774350562512993632791575760156398977659264577029333067721927341613185019404225295695398700543562896426273765019775390625 : Int) * (185322093674824402905367481878682723867971624398510009148145275638647092637342509348240524540837870620991308076538532242885588692722966178127554447855685207195847 : Int) = (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375 : Int) * 2542290467687 * 72895719836227920441586150405571669297119654263089681274174665189148544941775710545997422172506475275423105129522109410051097645884325339526603723681 := by decide +kernel
  have hBridge31 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) = N3.frac (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375) (185322093674824402905367481878682723867971624398510009148145275638647092637342509348240524540837870620991308076538532242885588692722966178127554447855685207195847) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2542290467687 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (343267212135 : Int) * (343267212135 : Int) * (6463240822092185191129969 : Int) = (117832378926935091258225 : Int) * 2542290467687 * 2542290467687 := by decide +kernel
  have hBridge36 : (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) = N3.frac (117832378926935091258225) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G009082P07LogY ^ 2) = (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogY) := pow_two q11EdgeS005G009082P07LogY
  have hBridge38 : (q11EdgeS005G009082P07LogY ^ 2) = N3.frac (117832378926935091258225) (6463240822092185191129969) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 6463240822092185191129969 - (117832378926935091258225 : Int) * 1) * (6463240822092185191129969 : Int) = (6345408443165250099871744 : Int) * 1 * 6463240822092185191129969 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2)) = N3.frac (6345408443165250099871744) (6463240822092185191129969) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (185322093674824402905367481878682723867971624398510009148145275638647092637342509348240524540837870620991308076538532242885588692722966178127554447855685207195847 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (6463240822092185191129969 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (181943456893910499700353817923390017980647084333202045731459186049320763518127900324587815697422785632729407102880547479969928906476278848682157723496187451932672 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (6345408443165250099871744 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375 : Int) * 6463240822092185191129969 * (181943456893910499700353817923390017980647084333202045731459186049320763518127900324587815697422785632729407102880547479969928906476278848682157723496187451932672 : Int) = (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375 : Int) * 185322093674824402905367481878682723867971624398510009148145275638647092637342509348240524540837870620991308076538532242885588692722966178127554447855685207195847 * (6345408443165250099871744 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))) = N3.frac (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375) (181943456893910499700353817923390017980647084333202045731459186049320763518127900324587815697422785632729407102880547479969928906476278848682157723496187451932672) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (181943456893910499700353817923390017980647084333202045731459186049320763518127900324587815697422785632729407102880547479969928906476278848682157723496187451932672 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375 : Int) * (90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 : Int) = (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375 : Int) * 1 * 181943456893910499700353817923390017980647084333202045731459186049320763518127900324587815697422785632729407102880547479969928906476278848682157723496187451932672 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2)))) = N3.frac (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375) (90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G009082P07LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G009082P07LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G009082P07LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G009082P07LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((180347354989 : Int) * 1099511627776 - (1442778839911 : Int) * 137438953472) * (1099511627776 : Int) = (1 : Int) * 137438953472 * 1099511627776 := by decide +kernel
  have hBridge70 : (q11EdgeS005G009082P07LogUp - q11EdgeS005G009082P07LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1442778839911 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1442778839911 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 1099511627776 * (1442778839911 : Int) = (1 : Int) * 1099511627776 * (1442778839911 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G009082P07LogUp - q11EdgeS005G009082P07LogDown) / q11EdgeS005G009082P07LogDown) = N3.frac (1) (1442778839911) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((599880923883221336730642788410191832411445210967367727939553614206452415904527209267303060469593142763371520464928560163025477737762781960 : Int) * 90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 - (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375 : Int) * 2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251) * (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) = (1903244739580434227883726813095678022503913269648358688566148549393447396926384492403691284381420380065360304006893100850626346163804296092181697676970070195422245 : Int) * 2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 * 90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) = N3.frac (1903244739580434227883726813095678022503913269648358688566148549393447396926384492403691284381420380065360304006893100850626346163804296092181697676970070195422245) (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G009082P07LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((1903244739580434227883726813095678022503913269648358688566148549393447396926384492403691284381420380065360304006893100850626346163804296092181697676970070195422245 : Int) * 1 + (0 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) * (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) = (1903244739580434227883726813095678022503913269648358688566148549393447396926384492403691284381420380065360304006893100850626346163804296092181697676970070195422245 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) + ((q11EdgeS005G009082P07LogK : Rat) * L2.lo)) = N3.frac (1903244739580434227883726813095678022503913269648358688566148549393447396926384492403691284381420380065360304006893100850626346163804296092181697676970070195422245) (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((599880923883221336730642788410191832411445210967367727939553614206452415904527209267303060469593142763371520464928560163025477737762781960 : Int) * 90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 + (918798330803698224980803335784004364041370128702530488641859899311219122275273153964589795168834295892805528082890544576272749884628381483724365234375 : Int) * 2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251) * (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) = (1903244739721929170827496339742721736214649941710729688386338244644293821420312237234083350091967208521360785574385152175391490028550299574414468425463622441515995 : Int) * 2207839937541158957156785569483987232227903464705607055190478819762879208145035181790721137685315945692749608332730078891236685164667082251 * 90971728446955249850176908961695008990323542166601022865729593024660381759063950162293907848711392816364703551440273739984964453238139424341078861748093725966336 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) = N3.frac (1903244739721929170827496339742721736214649941710729688386338244644293821420312237234083350091967208521360785574385152175391490028550299574414468425463622441515995) (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1442778839911 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((1903244739721929170827496339742721736214649941710729688386338244644293821420312237234083350091967208521360785574385152175391490028550299574414468425463622441515995 : Int) * 1442778839911 + (1 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) * (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) = (1903244739726784262194685823454683776107344193618877094517310749000067247894020906507059377192414216266699330278988120051029703033469780664348647493877465417923547 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 * 1442778839911 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) + ((q11EdgeS005G009082P07LogUp - q11EdgeS005G009082P07LogDown) / q11EdgeS005G009082P07LogDown)) = N3.frac (1903244739726784262194685823454683776107344193618877094517310749000067247894020906507059377192414216266699330278988120051029703033469780664348647493877465417923547) (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G009082P07LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((1903244739726784262194685823454683776107344193618877094517310749000067247894020906507059377192414216266699330278988120051029703033469780664348647493877465417923547 : Int) * 1 + (0 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) * (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Int) = (1903244739726784262194685823454683776107344193618877094517310749000067247894020906507059377192414216266699330278988120051029703033469780664348647493877465417923547 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) + ((q11EdgeS005G009082P07LogUp - q11EdgeS005G009082P07LogDown) / q11EdgeS005G009082P07LogDown)) + ((q11EdgeS005G009082P07LogK : Rat) * L2.hi)) = N3.frac (1903244739726784262194685823454683776107344193618877094517310749000067247894020906507059377192414216266699330278988120051029703033469780664348647493877465417923547) (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Nat) := by decide +kernel
  have hInt113 : (298742694092 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 ≤ (1903244739580434227883726813095678022503913269648358688566148549393447396926384492403691284381420380065360304006893100850626346163804296092181697676970070195422245 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (1903244739580434227883726813095678022503913269648358688566148549393447396926384492403691284381420380065360304006893100850626346163804296092181697676970070195422245 : Int) * 1099511627776 < ((298742694092 : Int)+1) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) + ((q11EdgeS005G009082P07LogK : Rat) * L2.lo))) = N3.frac (298742694092) 1099511627776 := root129_rdn_cert (298742694092 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 : Nat) := by decide +kernel
  have hInt117 : ((298742694116 : Int)-1) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 < (1903244739726784262194685823454683776107344193618877094517310749000067247894020906507059377192414216266699330278988120051029703033469780664348647493877465417923547 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (1903244739726784262194685823454683776107344193618877094517310749000067247894020906507059377192414216266699330278988120051029703033469780664348647493877465417923547 : Int) * 1099511627776 ≤ (298742694116 : Int) * 7004823090415554238463621990050515692254912746828278760661178662898849395447924162496630904350777246860082173460901077978842262899336735674263072354603216899407872 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) + ((q11EdgeS005G009082P07LogUp - q11EdgeS005G009082P07LogDown) / q11EdgeS005G009082P07LogDown)) + ((q11EdgeS005G009082P07LogK : Rat) * L2.hi))) = N3.frac (298742694116) 1099511627776 := root129_rup_cert (298742694116 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G009082P07LogPositive.lo = N3.frac (74685673523) (274877906944) := by simp only [q11EdgeS005G009082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G009082P07LogPositive.hi = N3.frac (74685673529) (274877906944) := by simp only [q11EdgeS005G009082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (298742694092 : Int) * 274877906944 = (74685673523 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) - ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) + ((q11EdgeS005G009082P07LogK : Rat) * L2.lo))) = q11EdgeS005G009082P07LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (298742694116 : Int) * 274877906944 = (74685673529 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogH0)) + ((2 : Rat) * ((q11EdgeS005G009082P07LogY * q11EdgeS005G009082P07LogP6) / ((1 : Rat) - (q11EdgeS005G009082P07LogY ^ 2))))) + ((q11EdgeS005G009082P07LogUp - q11EdgeS005G009082P07LogDown) / q11EdgeS005G009082P07LogDown)) + ((q11EdgeS005G009082P07LogK : Rat) * L2.hi))) = q11EdgeS005G009082P07LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G009082P07LogValue : QI := ⟨((74685673523 : Rat) / 274877906944), ((74685673529 : Rat) / 274877906944)⟩
theorem q11EdgeS005G009082P07LogValue_exact : logI q11EdgeS005G009082P07LogArgument = q11EdgeS005G009082P07LogValue := by
  refine q11LogI082_exact q11EdgeS005G009082P07LogArgument q11EdgeS005G009082P07LogK q11EdgeS005G009082P07LogPositive q11EdgeS005G009082P07LogValue q11EdgeS005G009082P07LogK_exact q11EdgeS005G009082P07LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P07LogArgument = N3.frac (583216360253368136033542247941513346089) (444457010228424199262303149576687890625) := by simp only [q11EdgeS005G009082P07LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (444457010228424199262303149576687890625 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 444457010228424199262303149576687890625 < (583216360253368136033542247941513346089 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G009082P07LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P07LogPositive.lo = N3.frac (74685673523) (274877906944) := by simp only [q11EdgeS005G009082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G009082P07LogPositive.hi = N3.frac (74685673529) (274877906944) := by simp only [q11EdgeS005G009082P07LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G009082P07LogValue.lo = N3.frac (74685673523) (274877906944) := by simp only [q11EdgeS005G009082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G009082P07LogValue.hi = N3.frac (74685673529) (274877906944) := by simp only [q11EdgeS005G009082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (74685673523 : Int) * 274877906944 = (74685673523 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G009082P07LogPositive.lo = q11EdgeS005G009082P07LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (74685673529 : Int) * 274877906944 = (74685673529 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G009082P07LogPositive.hi = q11EdgeS005G009082P07LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G009082P07AtanMagnitude : Rat := ((1917159643825107533 : Rat) / 24073654877343750000)
def q11EdgeS005G009082P07AtanReduced : Rat := ((1917159643825107533 : Rat) / 24073654877343750000)
def q11EdgeS005G009082P07AtanRatio : Rat := ((1917159643825107533 : Rat) / 24073654877343750000)
def q11EdgeS005G009082P07AtanDown : Rat := ((87562081097 : Rat) / 1099511627776)
def q11EdgeS005G009082P07AtanUp : Rat := ((43781040549 : Rat) / 549755813888)
def q11EdgeS005G009082P07AtanIndex : Nat := 0
theorem q11EdgeS005G009082P07AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G009082P07AtanArgument = q11EdgeS005G009082P07AtanMagnitude := by
  have hBridge1 : q11EdgeS005G009082P07AtanArgument = N3.frac (-1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (24073654877343750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-1917159643825107533 : Int) * 1 < (0 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P07AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G009082P07AtanArgument) = N3.frac (1917159643825107533) (24073654877343750000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-1917159643825107533) (24073654877343750000))
  have hBridge8 : q11EdgeS005G009082P07AtanMagnitude = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1917159643825107533 : Int) * 24073654877343750000 = (1917159643825107533 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G009082P07AtanArgument) = q11EdgeS005G009082P07AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G009082P07AtanReduced_exact : q11AtanPArg082 q11EdgeS005G009082P07AtanMagnitude = q11EdgeS005G009082P07AtanReduced := by
  have hBridge1 : q11EdgeS005G009082P07AtanMagnitude = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (24073654877343750000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (1917159643825107533 : Int) * 1 ≤ (1 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge6 : q11EdgeS005G009082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G009082P07AtanReduced = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1917159643825107533 : Int) * 24073654877343750000 = (1917159643825107533 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge11 : q11EdgeS005G009082P07AtanMagnitude = q11EdgeS005G009082P07AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G009082P07AtanIndex_exact : atIdx q11EdgeS005G009082P07AtanReduced = q11EdgeS005G009082P07AtanIndex := by
  have hBridge1 : q11EdgeS005G009082P07AtanReduced = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (24073654877343750000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (1917159643825107533 : Int) * 8 < (1 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge13 : q11EdgeS005G009082P07AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G009082P07AtanIndex]
theorem q11EdgeS005G009082P07AtanRatio_exact : (q11EdgeS005G009082P07AtanReduced - (q11EdgeS005G009082P07AtanIndex : Rat) / 4) / (1 + q11EdgeS005G009082P07AtanReduced * ((q11EdgeS005G009082P07AtanIndex : Rat) / 4)) = q11EdgeS005G009082P07AtanRatio := by
  have hBridge1 : q11EdgeS005G009082P07AtanReduced = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G009082P07AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G009082P07AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G009082P07AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((1917159643825107533 : Int) * 1 - (0 : Int) * 24073654877343750000) * (24073654877343750000 : Int) = (1917159643825107533 : Int) * 24073654877343750000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G009082P07AtanReduced - ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (1917159643825107533) (24073654877343750000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1917159643825107533 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 24073654877343750000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G009082P07AtanReduced * ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G009082P07AtanReduced * ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1917159643825107533 : Int) * 1 * (24073654877343750000 : Int) = (1917159643825107533 : Int) * 24073654877343750000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G009082P07AtanReduced - ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P07AtanReduced * ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat))))) = N3.frac (1917159643825107533) (24073654877343750000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G009082P07AtanRatio = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (24073654877343750000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (1917159643825107533 : Int) * 24073654877343750000 = (1917159643825107533 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G009082P07AtanReduced - ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G009082P07AtanReduced * ((q11EdgeS005G009082P07AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G009082P07AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G009082P07AtanDown_exact : rdn q11EdgeS005G009082P07AtanRatio = q11EdgeS005G009082P07AtanDown := by
  have hBridge1 : q11EdgeS005G009082P07AtanRatio = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (24073654877343750000 : Nat) := by decide +kernel
  have hInt3 : (87562081097 : Int) * 24073654877343750000 ≤ (1917159643825107533 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1917159643825107533 : Int) * 1099511627776 < ((87562081097 : Int)+1) * 24073654877343750000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G009082P07AtanRatio) = N3.frac (87562081097) 1099511627776 := root129_rdn_cert (87562081097 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87562081097 : Int) * 1099511627776 = (87562081097 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G009082P07AtanRatio) = q11EdgeS005G009082P07AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G009082P07AtanUp_exact : rup q11EdgeS005G009082P07AtanRatio = q11EdgeS005G009082P07AtanUp := by
  have hBridge1 : q11EdgeS005G009082P07AtanRatio = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (24073654877343750000 : Nat) := by decide +kernel
  have hInt3 : ((87562081098 : Int)-1) * 24073654877343750000 < (1917159643825107533 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (1917159643825107533 : Int) * 1099511627776 ≤ (87562081098 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G009082P07AtanRatio) = N3.frac (87562081098) 1099511627776 := root129_rup_cert (87562081098 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G009082P07AtanUp = N3.frac (43781040549) (549755813888) := by simp only [q11EdgeS005G009082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (87562081098 : Int) * 549755813888 = (43781040549 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G009082P07AtanRatio) = q11EdgeS005G009082P07AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G009082P07AtanH0 : Rat := ((8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G009082P07AtanH1 : Rat := ((2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G009082P07AtanH2 : Rat := ((1218905509198079332677508970111094350624976100426230667468736045018727066613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G009082P07AtanH3 : Rat := ((143978654305277311400259298995197217714059100678559 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G009082P07AtanH4 : Rat := ((13229179953346582479257255 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G009082P07AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G009082P07AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G009082P07AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G009082P07AtanP1 : Rat := ((7667118046037604723409 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G009082P07AtanP2 : Rat := ((58784699131875497822929379192850667392581281 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G009082P07AtanP3 : Rat := ((450709227544893745534951016304137707111490935094436000290555906929 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G009082P07AtanP4 : Rat := ((3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G009082P07AtanP5 : Rat := ((26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G009082P07AtanP6 : Rat := ((203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G009082P07AtanH6_exact : hsum (-q11EdgeS005G009082P07AtanDown ^ 2) 6 0 = q11EdgeS005G009082P07AtanH6 := by
  have hBridge1 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge8 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (-7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G009082P07AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G009082P07AtanH5_exact : hsum (-q11EdgeS005G009082P07AtanDown ^ 2) 5 1 = q11EdgeS005G009082P07AtanH5 := by
  have hBridge1 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge8 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (-7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P07AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G009082P07AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-7667118046037604723409 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH6)) = q11EdgeS005G009082P07AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P07AtanDown ^ 2) 5 0 q11EdgeS005G009082P07AtanH6 q11EdgeS005G009082P07AtanH5 q11EdgeS005G009082P07AtanH6_exact hBridge33
private theorem root158SharedFracBridge_434ad04baa21a0f6 : q11EdgeS005G009082P07AtanH4 = N3.frac (13229179953346582479257255) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanH4_exact : hsum (-q11EdgeS005G009082P07AtanDown ^ 2) 4 2 = q11EdgeS005G009082P07AtanH4 := by
  have hBridge1 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge8 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (-7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P07AtanH4 = N3.frac (13229179953346582479257255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_434ad04baa21a0f6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P07AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G009082P07AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-7667118046037604723409 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-7667118046037604723409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH5) = N3.frac (-7667118046037604723409) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-7667118046037604723409 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13229179953346582479257255 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH5)) = N3.frac (13229179953346582479257255) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13229179953346582479257255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13229179953346582479257255 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH5)) = q11EdgeS005G009082P07AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P07AtanDown ^ 2) 4 1 q11EdgeS005G009082P07AtanH5 q11EdgeS005G009082P07AtanH4 q11EdgeS005G009082P07AtanH5_exact hBridge33
private theorem root158SharedFracBridge_ea19dfb82fcbb988 : q11EdgeS005G009082P07AtanH3 = N3.frac (143978654305277311400259298995197217714059100678559) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanH3_exact : hsum (-q11EdgeS005G009082P07AtanDown ^ 2) 3 3 = q11EdgeS005G009082P07AtanH3 := by
  have hBridge1 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge8 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (-7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P07AtanH3 = N3.frac (143978654305277311400259298995197217714059100678559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea19dfb82fcbb988
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P07AtanH4 = N3.frac (13229179953346582479257255) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_434ad04baa21a0f6
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-7667118046037604723409 : Int) * (13229179953346582479257255 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-101429684354582500272214206244971604554031582295 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH4) = N3.frac (-101429684354582500272214206244971604554031582295) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-101429684354582500272214206244971604554031582295 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (143978654305277311400259298995197217714059100678559 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH4)) = N3.frac (143978654305277311400259298995197217714059100678559) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (143978654305277311400259298995197217714059100678559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (143978654305277311400259298995197217714059100678559 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH4)) = q11EdgeS005G009082P07AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P07AtanDown ^ 2) 3 2 q11EdgeS005G009082P07AtanH4 q11EdgeS005G009082P07AtanH3 q11EdgeS005G009082P07AtanH4_exact hBridge33
private theorem root158SharedFracBridge_b98cc9b756d2a0d4 : q11EdgeS005G009082P07AtanH2 = N3.frac (1218905509198079332677508970111094350624976100426230667468736045018727066613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanH2_exact : hsum (-q11EdgeS005G009082P07AtanDown ^ 2) 2 4 = q11EdgeS005G009082P07AtanH2 := by
  have hBridge1 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge8 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (-7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P07AtanH2 = N3.frac (1218905509198079332677508970111094350624976100426230667468736045018727066613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b98cc9b756d2a0d4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P07AtanH3 = N3.frac (143978654305277311400259298995197217714059100678559) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_ea19dfb82fcbb988
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-7667118046037604723409 : Int) * (143978654305277311400259298995197217714059100678559 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-1103901338668201544743239580749636168694048021714654101907410495411687631 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH3) = N3.frac (-1103901338668201544743239580749636168694048021714654101907410495411687631) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-1103901338668201544743239580749636168694048021714654101907410495411687631 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1218905509198079332677508970111094350624976100426230667468736045018727066613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH3)) = N3.frac (1218905509198079332677508970111094350624976100426230667468736045018727066613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1218905509198079332677508970111094350624976100426230667468736045018727066613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1218905509198079332677508970111094350624976100426230667468736045018727066613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH3)) = q11EdgeS005G009082P07AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P07AtanDown ^ 2) 2 3 q11EdgeS005G009082P07AtanH3 q11EdgeS005G009082P07AtanH2 q11EdgeS005G009082P07AtanH3_exact hBridge33
private theorem root158SharedFracBridge_58a49a85c672ee32 : q11EdgeS005G009082P07AtanH1 = N3.frac (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanH1_exact : hsum (-q11EdgeS005G009082P07AtanDown ^ 2) 1 5 = q11EdgeS005G009082P07AtanH1 := by
  have hBridge1 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge8 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (-7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P07AtanH1 = N3.frac (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58a49a85c672ee32
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P07AtanH2 = N3.frac (1218905509198079332677508970111094350624976100426230667468736045018727066613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_b98cc9b756d2a0d4
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7667118046037604723409 : Int) * (1218905509198079332677508970111094350624976100426230667468736045018727066613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-9345492425987249644646466601765023140701549788954216134851935082832345973504934201763243783443717 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH2) = N3.frac (-9345492425987249644646466601765023140701549788954216134851935082832345973504934201763243783443717) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-9345492425987249644646466601765023140701549788954216134851935082832345973504934201763243783443717 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH2)) = N3.frac (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH2)) = q11EdgeS005G009082P07AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P07AtanDown ^ 2) 1 4 q11EdgeS005G009082P07AtanH2 q11EdgeS005G009082P07AtanH1 q11EdgeS005G009082P07AtanH2_exact hBridge33
private theorem root158SharedFracBridge_108033f1d8dfb09c : q11EdgeS005G009082P07AtanH0 = N3.frac (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanH0_exact : hsum (-q11EdgeS005G009082P07AtanDown ^ 2) 0 6 = q11EdgeS005G009082P07AtanH0 := by
  have hBridge1 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge8 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (-7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G009082P07AtanH0 = N3.frac (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_108033f1d8dfb09c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G009082P07AtanH1 = N3.frac (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_58a49a85c672ee32
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-7667118046037604723409 : Int) * (2457719534062663895521603604024067669225422173532979733153981121951831437303134901074757966628301563 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-18843625791710983911481668405136387822356855812743573790324116460065071642995189291823476913861647538173982430588057388267 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH1) = N3.frac (-18843625791710983911481668405136387822356855812743573790324116460065071642995189291823476913861647538173982430588057388267) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-18843625791710983911481668405136387822356855812743573790324116460065071642995189291823476913861647538173982430588057388267 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH1)) = N3.frac (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G009082P07AtanDown ^ 2)) * q11EdgeS005G009082P07AtanH1)) = q11EdgeS005G009082P07AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G009082P07AtanDown ^ 2) 0 5 q11EdgeS005G009082P07AtanH1 q11EdgeS005G009082P07AtanH0 q11EdgeS005G009082P07AtanH1_exact hBridge33
theorem q11EdgeS005G009082P07AtanP0_exact : (q11EdgeS005G009082P07AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G009082P07AtanP0 := by
  have hBridge1 : q11EdgeS005G009082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G009082P07AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_b67e894f7bd9d9b5 : q11EdgeS005G009082P07AtanP1 = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanP1_exact : (q11EdgeS005G009082P07AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G009082P07AtanP1 := by
  have hBridge1 : q11EdgeS005G009082P07AtanP1 = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b67e894f7bd9d9b5
  have hBridge2 : q11EdgeS005G009082P07AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G009082P07AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge10 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (7667118046037604723409 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P07AtanP0 * (q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7667118046037604723409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (7667118046037604723409 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P07AtanP0 * (q11EdgeS005G009082P07AtanDown ^ 2)) = q11EdgeS005G009082P07AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07AtanDown ^ 2) 0 q11EdgeS005G009082P07AtanP0 q11EdgeS005G009082P07AtanP1 q11EdgeS005G009082P07AtanP0_exact hBridge19
private theorem root158SharedFracBridge_971cf79358449584 : q11EdgeS005G009082P07AtanP2 = N3.frac (58784699131875497822929379192850667392581281) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanP2_exact : (q11EdgeS005G009082P07AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G009082P07AtanP2 := by
  have hBridge1 : q11EdgeS005G009082P07AtanP2 = N3.frac (58784699131875497822929379192850667392581281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_971cf79358449584
  have hBridge2 : q11EdgeS005G009082P07AtanP1 = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_b67e894f7bd9d9b5
  have hBridge3 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge10 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7667118046037604723409 : Int) * (7667118046037604723409 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (58784699131875497822929379192850667392581281 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P07AtanP1 * (q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (58784699131875497822929379192850667392581281) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (58784699131875497822929379192850667392581281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (58784699131875497822929379192850667392581281 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P07AtanP1 * (q11EdgeS005G009082P07AtanDown ^ 2)) = q11EdgeS005G009082P07AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07AtanDown ^ 2) 1 q11EdgeS005G009082P07AtanP1 q11EdgeS005G009082P07AtanP2 q11EdgeS005G009082P07AtanP1_exact hBridge19
private theorem root158SharedFracBridge_4615775172dcc0d8 : q11EdgeS005G009082P07AtanP3 = N3.frac (450709227544893745534951016304137707111490935094436000290555906929) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanP3_exact : (q11EdgeS005G009082P07AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G009082P07AtanP3 := by
  have hBridge1 : q11EdgeS005G009082P07AtanP3 = N3.frac (450709227544893745534951016304137707111490935094436000290555906929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4615775172dcc0d8
  have hBridge2 : q11EdgeS005G009082P07AtanP2 = N3.frac (58784699131875497822929379192850667392581281) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_971cf79358449584
  have hBridge3 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge10 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (58784699131875497822929379192850667392581281 : Int) * (7667118046037604723409 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (450709227544893745534951016304137707111490935094436000290555906929 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P07AtanP2 * (q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (450709227544893745534951016304137707111490935094436000290555906929) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (450709227544893745534951016304137707111490935094436000290555906929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (450709227544893745534951016304137707111490935094436000290555906929 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P07AtanP2 * (q11EdgeS005G009082P07AtanDown ^ 2)) = q11EdgeS005G009082P07AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07AtanDown ^ 2) 2 q11EdgeS005G009082P07AtanP2 q11EdgeS005G009082P07AtanP3 q11EdgeS005G009082P07AtanP2_exact hBridge19
private theorem root158SharedFracBridge_727c222cf18f1fea : q11EdgeS005G009082P07AtanP4 = N3.frac (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanP4_exact : (q11EdgeS005G009082P07AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G009082P07AtanP4 := by
  have hBridge1 : q11EdgeS005G009082P07AtanP4 = N3.frac (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_727c222cf18f1fea
  have hBridge2 : q11EdgeS005G009082P07AtanP3 = N3.frac (450709227544893745534951016304137707111490935094436000290555906929) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_4615775172dcc0d8
  have hBridge3 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge10 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (450709227544893745534951016304137707111490935094436000290555906929 : Int) * (7667118046037604723409 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P07AtanP3 * (q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P07AtanP3 * (q11EdgeS005G009082P07AtanDown ^ 2)) = q11EdgeS005G009082P07AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07AtanDown ^ 2) 3 q11EdgeS005G009082P07AtanP3 q11EdgeS005G009082P07AtanP4 q11EdgeS005G009082P07AtanP3_exact hBridge19
private theorem root158SharedFracBridge_9d5c1a36c2321db3 : q11EdgeS005G009082P07AtanP5 = N3.frac (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanP5_exact : (q11EdgeS005G009082P07AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G009082P07AtanP5 := by
  have hBridge1 : q11EdgeS005G009082P07AtanP5 = N3.frac (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d5c1a36c2321db3
  have hBridge2 : q11EdgeS005G009082P07AtanP4 = N3.frac (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_727c222cf18f1fea
  have hBridge3 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge10 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3455640852025123907383264634262630300374055230326140040959619474473010939248916191600961 : Int) * (7667118046037604723409 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P07AtanP4 * (q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P07AtanP4 * (q11EdgeS005G009082P07AtanDown ^ 2)) = q11EdgeS005G009082P07AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07AtanDown ^ 2) 4 q11EdgeS005G009082P07AtanP4 q11EdgeS005G009082P07AtanP5 q11EdgeS005G009082P07AtanP4_exact hBridge19
private theorem root158SharedFracBridge_559c136c31ba2493 : q11EdgeS005G009082P07AtanP6 = N3.frac (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanP6_exact : (q11EdgeS005G009082P07AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G009082P07AtanP6 := by
  have hBridge1 : q11EdgeS005G009082P07AtanP6 = N3.frac (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_559c136c31ba2493
  have hBridge2 : q11EdgeS005G009082P07AtanP5 = N3.frac (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_9d5c1a36c2321db3
  have hBridge3 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (87562081097 : Int) * (87562081097 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (7667118046037604723409 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G009082P07AtanDown ^ 2) = (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanDown) := pow_two q11EdgeS005G009082P07AtanDown
  have hBridge10 : (q11EdgeS005G009082P07AtanDown ^ 2) = N3.frac (7667118046037604723409) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (26494806337186591574125506797804703678951217163744623709740781915127944933546222530971208509630381787303596049 : Int) * (7667118046037604723409 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G009082P07AtanP5 * (q11EdgeS005G009082P07AtanDown ^ 2)) = N3.frac (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G009082P07AtanP5 * (q11EdgeS005G009082P07AtanDown ^ 2)) = q11EdgeS005G009082P07AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G009082P07AtanDown ^ 2) 5 q11EdgeS005G009082P07AtanP5 q11EdgeS005G009082P07AtanP6 q11EdgeS005G009082P07AtanP5_exact hBridge19
def q11EdgeS005G009082P07AtanSeries : QI := ⟨((12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Rat) / (45045 * 2 ^ 520)), ((12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G009082P07AtanShifted : QI := ⟨((12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Rat) / (45045 * 2 ^ 520)), ((12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G009082P07AtanPositive : QI := ⟨((12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Rat) / (45045 * 2 ^ 520)), ((12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G009082P07AtanValue : QI := ⟨((-87377673403 : Rat) / 1099511627776), ((-87377673401 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_578c71595d09804e : q11EdgeS005G009082P07AtanSeries.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2ff268b862b4e33c : q11EdgeS005G009082P07AtanSeries.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanSeries_exact : atser q11EdgeS005G009082P07AtanRatio = q11EdgeS005G009082P07AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G009082P07AtanRatio q11EdgeS005G009082P07AtanDown q11EdgeS005G009082P07AtanUp q11EdgeS005G009082P07AtanH0 q11EdgeS005G009082P07AtanP6 q11EdgeS005G009082P07AtanSeries
    q11EdgeS005G009082P07AtanDown_exact q11EdgeS005G009082P07AtanUp_exact q11EdgeS005G009082P07AtanH0_exact q11EdgeS005G009082P07AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P07AtanDown = N3.frac (87562081097) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082P07AtanUp = N3.frac (43781040549) (549755813888) := by simp only [q11EdgeS005G009082P07AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G009082P07AtanH0 = N3.frac (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_108033f1d8dfb09c
  have hBridge7 : q11EdgeS005G009082P07AtanP6 = N3.frac (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_559c136c31ba2493
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 1099511627776 ≤ (87562081097 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G009082P07AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (87562081097 : Int) * (8928652201779427279246278262585299756730073716340515898167910553953278938645359550099897672201815938387230508454982007159573 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (781811368179117819131576682263922278178853086288996427142196377648299204374727060248570674424736929747729833170567678684582365645891581 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanH0) = N3.frac (781811368179117819131576682263922278178853086288996427142196377648299204374727060248570674424736929747729833170567678684582365645891581) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (87562081097 : Int) * (203138807794114806991294142005712556364752862640057506637079525040943492601892289224413735254409801223452252567916823051333710211041 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (17787256762016176409100200235285237097681673670851616916899573118873336344601312164727094718627318941599575957659259360371481327509069026791977 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanP6) = N3.frac (17787256762016176409100200235285237097681673670851616916899573118873336344601312164727094718627318941599575957659259360371481327509069026791977) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (17787256762016176409100200235285237097681673670851616916899573118873336344601312164727094718627318941599575957659259360371481327509069026791977 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (17787256762016176409100200235285237097681673670851616916899573118873336344601312164727094718627318941599575957659259360371481327509069026791977 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanP6) / (13 : Rat)) = N3.frac (17787256762016176409100200235285237097681673670851616916899573118873336344601312164727094718627318941599575957659259360371481327509069026791977) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt30 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt32 : ((781811368179117819131576682263922278178853086288996427142196377648299204374727060248570674424736929747729833170567678684582365645891581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (17787256762016176409100200235285237097681673670851616916899573118873336344601312164727094718627318941599575957659259360371481327509069026791977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanH0) - ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanP6) / (13 : Rat))) = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt35 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt37 : ((781811368179117819131576682263922278178853086288996427142196377648299204374727060248570674424736929747729833170567678684582365645891581 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (17787256762016176409100200235285237097681673670851616916899573118873336344601312164727094718627318941599575957659259360371481327509069026791977 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12286975337779731747327325529263180739637859444192143840130688742613071235849146052606680683643855888300973994543318455861748606822897824206619148281361786555633 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanH0) + ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanP6) / (13 : Rat))) = N3.frac (12286975337779731747327325529263180739637859444192143840130688742613071235849146052606680683643855888300973994543318455861748606822897824206619148281361786555633) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((43781040549 : Int) * 1099511627776 - (87562081097 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge43 : (q11EdgeS005G009082P07AtanUp - q11EdgeS005G009082P07AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt47 : ((12286975337779731747327325529263180739637859444192143840130688742613071235849146052606680683643855888300973994543318455861748606822897824206619148281361786555633 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanH0) + ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P07AtanUp - q11EdgeS005G009082P07AtanDown)) = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G009082P07AtanSeries.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_578c71595d09804e
  have hBridge52 : q11EdgeS005G009082P07AtanSeries.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ff268b862b4e33c
  have hInt53 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanH0) - ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanP6) / (13 : Rat))) = q11EdgeS005G009082P07AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanH0) + ((q11EdgeS005G009082P07AtanDown * q11EdgeS005G009082P07AtanP6) / (13 : Rat))) + (q11EdgeS005G009082P07AtanUp - q11EdgeS005G009082P07AtanDown)) = q11EdgeS005G009082P07AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_26749619e44abb45 : q11EdgeS005G009082P07AtanShifted.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c85f0b66758c8036 : q11EdgeS005G009082P07AtanShifted.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanShifted_exact : atanS q11EdgeS005G009082P07AtanReduced = q11EdgeS005G009082P07AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G009082P07AtanReduced q11EdgeS005G009082P07AtanRatio q11EdgeS005G009082P07AtanIndex q11EdgeS005G009082P07AtanSeries q11EdgeS005G009082P07AtanShifted
    q11EdgeS005G009082P07AtanIndex_exact q11EdgeS005G009082P07AtanRatio_exact q11EdgeS005G009082P07AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P07AtanSeries.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_578c71595d09804e
  have hBridge5 : q11EdgeS005G009082P07AtanSeries.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_2ff268b862b4e33c
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt8 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt9 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G009082P07AtanSeries.lo) = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : ((0 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * 1) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * 1 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G009082P07AtanSeries.hi) = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G009082P07AtanShifted.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26749619e44abb45
  have hBridge17 : q11EdgeS005G009082P07AtanShifted.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c85f0b66758c8036
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt20 : (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G009082P07AtanSeries.lo) = q11EdgeS005G009082P07AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt23 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt24 : (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G009082P07AtanSeries.hi) = q11EdgeS005G009082P07AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G009082P07AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_1b9dc23360540783 : q11EdgeS005G009082P07AtanPositive.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_32994293f829502a : q11EdgeS005G009082P07AtanPositive.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G009082P07AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G009082P07AtanPositive_exact : atanP q11EdgeS005G009082P07AtanMagnitude = q11EdgeS005G009082P07AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G009082P07AtanMagnitude q11EdgeS005G009082P07AtanReduced q11EdgeS005G009082P07AtanShifted q11EdgeS005G009082P07AtanPositive
    q11EdgeS005G009082P07AtanReduced_exact q11EdgeS005G009082P07AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P07AtanMagnitude = N3.frac (1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (24073654877343750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (1917159643825107533 : Int) * 1 ≤ (1 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P07AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P07AtanShifted.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_26749619e44abb45
  have hBridge10 : q11EdgeS005G009082P07AtanShifted.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_c85f0b66758c8036
  have hBridge11 : q11EdgeS005G009082P07AtanPositive.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b9dc23360540783
  have hBridge12 : q11EdgeS005G009082P07AtanPositive.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32994293f829502a
  have hInt13 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt14 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt15 : (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G009082P07AtanShifted.lo = q11EdgeS005G009082P07AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt19 : (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G009082P07AtanShifted.hi = q11EdgeS005G009082P07AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G009082P07AtanValue_exact : atanI q11EdgeS005G009082P07AtanArgument = q11EdgeS005G009082P07AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G009082P07AtanArgument q11EdgeS005G009082P07AtanMagnitude q11EdgeS005G009082P07AtanPositive q11EdgeS005G009082P07AtanValue
    q11EdgeS005G009082P07AtanMagnitude_exact q11EdgeS005G009082P07AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P07AtanArgument = N3.frac (-1917159643825107533) (24073654877343750000) := by simp only [q11EdgeS005G009082P07AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (24073654877343750000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-1917159643825107533 : Int) * 1 < (0 : Int) * 24073654877343750000 := by decide +kernel
  have hBridge8 : q11EdgeS005G009082P07AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G009082P07AtanPositive.lo = N3.frac (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_1b9dc23360540783
  have hBridge10 : q11EdgeS005G009082P07AtanPositive.hi = N3.frac (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_32994293f829502a
  have hBridge11 : (-q11EdgeS005G009082P07AtanPositive.hi) = N3.frac (-12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt12 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt13 : (-87377673403 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) ≤ (-12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 140777884156509721782551559474345657087651994486808059262882301568811425481802568055160877427630394881662623269530150703418112012082249076023573764423164343877632 rfl
  have hInt14 : (-12286975337920350910776309399325764786853892620434589443467032368103521961095470922581817026002175076713468990384212859974112368151223278271092689092983627533553 : Int) * 1099511627776 < ((-87377673403 : Int)+1) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13834521143781935523128301272965021648298862060669536820204501690694970866271140378769472079167215332813532903784476921722967962641369034245124787763474530828287 rfl
  have hBridge15 : (rdn (-q11EdgeS005G009082P07AtanPositive.hi)) = N3.frac (-87377673403) 1099511627776 := root129_rdn_cert (-87377673403 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G009082P07AtanPositive.lo) = N3.frac (-12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023) (((45045 * 2 ^ 520 : Nat) : Int)))
  have hInt17 : 0 < ((45045 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt18 : ((-87377673401 : Int)-1) * ((45045 * 2 ^ 520 : Nat) : Int) < (-12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 140913416215267715081908067862750746131636227653818753433626302037981375531279084610888210692913077426836044679519963897574690653397882224985212972574351915220991 rfl
  have hInt19 : (-12286975337779608481637964757160665675250228917499056906132149740907837121807432260385812596550554329534573907223053170800362028155530449841019510433006118155023 : Int) * 1099511627776 ≤ (-87377673401 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13698989085023942223771792884559932604314628893658842649460501221525020816794623823042138813884532787640111493794663727566389321325735885283485579612286959484928 rfl
  have hBridge20 : (rup (-q11EdgeS005G009082P07AtanPositive.lo)) = N3.frac (-87377673401) 1099511627776 := root129_rup_cert (-87377673401 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G009082P07AtanValue.lo = N3.frac (-87377673403) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G009082P07AtanValue.hi = N3.frac (-87377673401) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-87377673403 : Int) * 1099511627776 = (-87377673403 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G009082P07AtanPositive.hi)) = q11EdgeS005G009082P07AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-87377673401 : Int) * 1099511627776 = (-87377673401 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G009082P07AtanPositive.lo)) = q11EdgeS005G009082P07AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G009082P07 : EV := ⟨⟨((-13372894297 : Rat) / 1099511627776), ((-13372894293 : Rat) / 1099511627776)⟩, ⟨((74685673523 : Rat) / 549755813888), ((74685673529 : Rat) / 549755813888)⟩, ⟨((-87377673403 : Rat) / 1099511627776), ((-87377673401 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G009082P07AtU_exact : edge q11EdgeS005G009082P07U q11EdgeS005G009082Y = q11EdgeS005G009082P07 := by
  refine q11Edge082_exact q11EdgeS005G009082P07U q11EdgeS005G009082Y q11EdgeS005G009082P07LogArgument q11EdgeS005G009082P07AtanArgument q11EdgeS005G009082P07LogValue q11EdgeS005G009082P07AtanValue q11EdgeS005G009082P07
    q11EdgeS005G009082P07LogArgument_exact q11EdgeS005G009082P07AtanArgument_exact q11EdgeS005G009082P07LogValue_exact q11EdgeS005G009082P07AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G009082P07U = N3.frac (-1917159643825107533) (21082149089417430625) := by simp only [q11EdgeS005G009082P07U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G009082Y = N3.frac (38517847803750000) (33731438543067889) := by simp only [q11EdgeS005G009082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (21082149089417430625 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-1917159643825107533 : Int) * 1 < (0 : Int) * 21082149089417430625 := by decide +kernel
  have hBridge19 : q11EdgeS005G009082P07U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (33731438543067889 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 33731438543067889 ≤ (38517847803750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G009082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G009082P07LogValue.lo = N3.frac (74685673523) (274877906944) := by simp only [q11EdgeS005G009082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G009082P07LogValue.hi = N3.frac (74685673529) (274877906944) := by simp only [q11EdgeS005G009082P07LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (74685673523 : Int) * (549755813888 : Int) = (74685673523 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.lo) = N3.frac (74685673523) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (74685673529 : Int) * (549755813888 : Int) = (74685673529 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.hi) = N3.frac (74685673529) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G009082P07AtanValue.lo = N3.frac (-87377673403) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G009082P07AtanValue.hi = N3.frac (-87377673401) (1099511627776) := by simp only [q11EdgeS005G009082P07AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((74685673529 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-475070140359 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.hi) - (1 : Rat)) = N3.frac (-475070140359) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (11590034031160837661020651520000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-1917159643825107533 : Int) * (-475070140359 : Int) * (11590034031160837661020651520000 : Int) = (910785301082604283350578224347 : Int) * 21082149089417430625 * 549755813888 := by decide +kernel
  have hBridge47 : (q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.hi) - (1 : Rat))) = N3.frac (910785301082604283350578224347) (11590034031160837661020651520000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (38517847803750000 : Int) * (-87377673403 : Int) * (2318006806232167532204130304 : Int) = (-210349995348908021166328125 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.lo) = N3.frac (-210349995348908021166328125) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (11590034031160837661020651520000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (11590034031160837661020651520000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((910785301082604283350578224347 : Int) * 2318006806232167532204130304 + (-210349995348908021166328125 : Int) * 11590034031160837661020651520000) * (11590034031160837661020651520000 : Int) = (-140964675661935822481062400653 : Int) * 11590034031160837661020651520000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.lo)) = N3.frac (-140964675661935822481062400653) (11590034031160837661020651520000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((74685673523 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-475070140365 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.lo) - (1 : Rat)) = N3.frac (-475070140365) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (21082149089417430625 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (2318006806232167532204130304000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-1917159643825107533 : Int) * (-475070140365 : Int) * (2318006806232167532204130304000 : Int) = (182157060218821448242705773909 : Int) * 21082149089417430625 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.lo) - (1 : Rat))) = N3.frac (182157060218821448242705773909) (2318006806232167532204130304000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (33731438543067889 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (38517847803750000 : Int) * (-87377673401 : Int) * (2318006806232167532204130304 : Int) = (-210349995344093290190859375 : Int) * 33731438543067889 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.hi) = N3.frac (-210349995344093290190859375) (2318006806232167532204130304) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (2318006806232167532204130304000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (2318006806232167532204130304 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (2318006806232167532204130304000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((182157060218821448242705773909 : Int) * 2318006806232167532204130304 + (-210349995344093290190859375 : Int) * 2318006806232167532204130304000) * (2318006806232167532204130304000 : Int) = (-28192935125271841948153601091 : Int) * 2318006806232167532204130304000 * 2318006806232167532204130304 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.hi)) = N3.frac (-28192935125271841948153601091) (2318006806232167532204130304000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (11590034031160837661020651520000 : Nat) := by decide +kernel
  have hInt79 : (-13372894297 : Int) * 11590034031160837661020651520000 ≤ (-140964675661935822481062400653 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-140964675661935822481062400653 : Int) * 1099511627776 < ((-13372894297 : Int)+1) * 11590034031160837661020651520000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.lo))) = N3.frac (-13372894297) 1099511627776 := root129_rdn_cert (-13372894297 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (2318006806232167532204130304000 : Nat) := by decide +kernel
  have hInt83 : ((-13372894293 : Int)-1) * 2318006806232167532204130304000 < (-28192935125271841948153601091 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-28192935125271841948153601091 : Int) * 1099511627776 ≤ (-13372894293 : Int) * 2318006806232167532204130304000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.hi))) = N3.frac (-13372894293) 1099511627776 := root129_rup_cert (-13372894293 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G009082P07.g.lo = N3.frac (-13372894297) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-13372894297 : Int) * 1099511627776 = (-13372894297 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.hi) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.lo))) = q11EdgeS005G009082P07.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G009082P07.g.hi = N3.frac (-13372894293) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-13372894293 : Int) * 1099511627776 = (-13372894293 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G009082P07U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.lo) - (1 : Rat))) + (q11EdgeS005G009082Y * q11EdgeS005G009082P07AtanValue.hi))) = q11EdgeS005G009082P07.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G009082P07.l.lo = N3.frac (74685673523) (549755813888) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (74685673523 : Int) * 549755813888 = (74685673523 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.lo) = q11EdgeS005G009082P07.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G009082P07.l.hi = N3.frac (74685673529) (549755813888) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (74685673529 : Int) * 549755813888 = (74685673529 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G009082P07LogValue.hi) = q11EdgeS005G009082P07.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G009082P07.a.lo = N3.frac (-87377673403) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-87377673403 : Int) * 1099511627776 = (-87377673403 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G009082P07AtanValue.lo = q11EdgeS005G009082P07.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G009082P07.a.hi = N3.frac (-87377673401) (1099511627776) := by simp only [q11EdgeS005G009082P07, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-87377673401 : Int) * 1099511627776 = (-87377673401 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G009082P07AtanValue.hi = q11EdgeS005G009082P07.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G009082P07_exact : edge (q11EdgeS005G009082X - pinnedEdge 7) q11EdgeS005G009082Y = q11EdgeS005G009082P07 := by
  rw [q11EdgeS005G009082P07U_exact]
  exact q11EdgeS005G009082P07AtU_exact

end Li2Lean.P0.Q11Data
end
