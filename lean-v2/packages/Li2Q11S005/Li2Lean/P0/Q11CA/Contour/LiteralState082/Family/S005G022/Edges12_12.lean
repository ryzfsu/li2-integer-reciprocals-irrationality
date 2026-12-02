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

def q11EdgeS005G022082F03U : Rat := ((6835445765425789266981 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082F03LogArgument : Rat := ((49164365998053884563424414320806217296854361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082F03AtanArgument : Rat := ((21294223568304639461 : Rat) / 4867243287500000000)
theorem q11EdgeS005G022082F03U_exact : q11EdgeS005G022082X + frequencyEdge 3 = q11EdgeS005G022082F03U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : frequencyEdge 3 = N3.frac (7) (2) := by simp only [frequencyEdge, frequencyEdge2Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 2 + (7 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (6835445765425789266981 : Int) * 1802050350894318845000 * 2 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X + frequencyEdge 3) = N3.frac (6835445765425789266981) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge2).trans (N3.add hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082F03U = N3.frac (6835445765425789266981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (6835445765425789266981 : Int) * 1802050350894318845000 = (6835445765425789266981 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X + frequencyEdge 3) = q11EdgeS005G022082F03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082F03LogArgument_exact : q11EdgeS005G022082F03U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082F03LogArgument := by
  have hBridge1 : q11EdgeS005G022082F03U = N3.frac (6835445765425789266981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (6835445765425789266981 : Int) * (6835445765425789266981 : Int) * (3247385467158337676087497696522134025000000 : Int) = (46723318812077354108716758070806217296854361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03U * q11EdgeS005G022082F03U) = N3.frac (46723318812077354108716758070806217296854361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03U ^ 2) = (q11EdgeS005G022082F03U * q11EdgeS005G022082F03U) := pow_two q11EdgeS005G022082F03U
  have hBridge8 : (q11EdgeS005G022082F03U ^ 2) = N3.frac (46723318812077354108716758070806217296854361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((46723318812077354108716758070806217296854361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (49164365998053884563424414320806217296854361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082F03U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (49164365998053884563424414320806217296854361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082F03LogArgument = N3.frac (49164365998053884563424414320806217296854361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (49164365998053884563424414320806217296854361 : Int) * 3247385467158337676087497696522134025000000 = (49164365998053884563424414320806217296854361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082F03U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082F03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082F03AtanArgument_exact : q11EdgeS005G022082F03U / q11EdgeS005G022082Y = q11EdgeS005G022082F03AtanArgument := by
  have hBridge1 : q11EdgeS005G022082F03U = N3.frac (6835445765425789266981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (4867243287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (6835445765425789266981 : Int) * 360410070178863769 * (4867243287500000000 : Int) = (21294223568304639461 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F03U / q11EdgeS005G022082Y) = N3.frac (21294223568304639461) (4867243287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082F03AtanArgument = N3.frac (21294223568304639461) (4867243287500000000) := by simp only [q11EdgeS005G022082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (4867243287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (4867243287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (21294223568304639461 : Int) * 4867243287500000000 = (21294223568304639461 : Int) * 4867243287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F03U / q11EdgeS005G022082Y) = q11EdgeS005G022082F03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082F03LogK : Int := 4
def q11EdgeS005G022082F03LogDown : Rat := ((1040390658765 : Rat) / 1099511627776)
def q11EdgeS005G022082F03LogUp : Rat := ((520195329383 : Rat) / 549755813888)
def q11EdgeS005G022082F03LogY : Rat := ((-59120969011 : Rat) / 2139902286541)
theorem q11EdgeS005G022082F03LogK_exact : logRed q11EdgeS005G022082F03LogArgument = q11EdgeS005G022082F03LogK := by
  have hBridge1 : q11EdgeS005G022082F03LogArgument = N3.frac (49164365998053884563424414320806217296854361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (155773934938144394464843787164669242859241 : Int) * 49164365998053884563424414320806217296854361 + (-2358367008693195571106744213013364035056912 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082F03LogArgument.num = (49164365998053884563424414320806217296854361 : Int) ∧ q11EdgeS005G022082F03LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (155773934938144394464843787164669242859241) (-2358367008693195571106744213013364035056912) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 145 ≤ 49164365998053884563424414320806217296854361 := by decide +kernel
  have hInt6 : (49164365998053884563424414320806217296854361 : Nat) < 2 ^ (145 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 49164365998053884563424414320806217296854361 = 145 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hBridge11 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt12 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge14 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (4 : Int) = (16 : Rat) := hBridge14
  have hBridge16 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge15.trans hBridge11
  have hInt17 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (51958167474533402817399963144354144400000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (49164365998053884563424414320806217296854361 : Int) * 1 * (51958167474533402817399963144354144400000000 : Int) = (49164365998053884563424414320806217296854361 : Int) * 3247385467158337676087497696522134025000000 * (16 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F03LogArgument / pow2z (4 : Int)) = N3.frac (49164365998053884563424414320806217296854361) (51958167474533402817399963144354144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (51958167474533402817399963144354144400000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (49164365998053884563424414320806217296854361 : Int) * 3 ≤ (4 : Int) * 51958167474533402817399963144354144400000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G022082F03LogArgument / pow2z (4 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (51958167474533402817399963144354144400000000 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 51958167474533402817399963144354144400000000 ≤ (49164365998053884563424414320806217296854361 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G022082F03LogArgument / pow2z (4 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (145 : Int) - 141 = 4 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082F03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082F03LogArgument.den : Int) = 4 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 49164365998053884563424414320806217296854361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = 4
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G022082F03LogArgument (4) he hBridge42 hBridge46
theorem q11EdgeS005G022082F03LogDown_exact : rdn (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK) = q11EdgeS005G022082F03LogDown := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogArgument = N3.frac (49164365998053884563424414320806217296854361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51958167474533402817399963144354144400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49164365998053884563424414320806217296854361 : Int) * 1 * (51958167474533402817399963144354144400000000 : Int) = (49164365998053884563424414320806217296854361 : Int) * 3247385467158337676087497696522134025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK) = N3.frac (49164365998053884563424414320806217296854361) (51958167474533402817399963144354144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51958167474533402817399963144354144400000000 : Nat) := by decide +kernel
  have hInt17 : (1040390658765 : Int) * 51958167474533402817399963144354144400000000 ≤ (49164365998053884563424414320806217296854361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (49164365998053884563424414320806217296854361 : Int) * 1099511627776 < ((1040390658765 : Int)+1) * 51958167474533402817399963144354144400000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK)) = N3.frac (1040390658765) 1099511627776 := root129_rdn_cert (1040390658765 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F03LogDown = N3.frac (1040390658765) (1099511627776) := by simp only [q11EdgeS005G022082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1040390658765 : Int) * 1099511627776 = (1040390658765 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK)) = q11EdgeS005G022082F03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F03LogUp_exact : rup (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK) = q11EdgeS005G022082F03LogUp := by
  have hBridge1 : (16 : Rat) = N3.frac (16) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (16 : Int)
  have hInt2 : 0 ≤ (4 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 4) = 16 := by decide +kernel
  have hBridge4 : pow2z (4 : Int) = (16 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (4 : Int) = (16 : Rat) := hBridge4
  have hBridge6 : pow2z (4 : Int) = N3.frac (16) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082F03LogK = pow2z (4 : Int) := by simp only [q11EdgeS005G022082F03LogK]
  have hBridge8 : pow2z q11EdgeS005G022082F03LogK = N3.frac (16) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogArgument = N3.frac (49164365998053884563424414320806217296854361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (51958167474533402817399963144354144400000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (49164365998053884563424414320806217296854361 : Int) * 1 * (51958167474533402817399963144354144400000000 : Int) = (49164365998053884563424414320806217296854361 : Int) * 3247385467158337676087497696522134025000000 * (16 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK) = N3.frac (49164365998053884563424414320806217296854361) (51958167474533402817399963144354144400000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (51958167474533402817399963144354144400000000 : Nat) := by decide +kernel
  have hInt17 : ((1040390658766 : Int)-1) * 51958167474533402817399963144354144400000000 < (49164365998053884563424414320806217296854361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (49164365998053884563424414320806217296854361 : Int) * 1099511627776 ≤ (1040390658766 : Int) * 51958167474533402817399963144354144400000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK)) = N3.frac (1040390658766) 1099511627776 := root129_rup_cert (1040390658766 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082F03LogUp = N3.frac (520195329383) (549755813888) := by simp only [q11EdgeS005G022082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1040390658766 : Int) * 549755813888 = (520195329383 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082F03LogArgument / pow2z q11EdgeS005G022082F03LogK)) = q11EdgeS005G022082F03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082F03LogY_exact : logCoordinate q11EdgeS005G022082F03LogDown = q11EdgeS005G022082F03LogY := by
  have hBridge1 : q11EdgeS005G022082F03LogDown = N3.frac (1040390658765) (1099511627776) := by simp only [q11EdgeS005G022082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1040390658765 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-59120969011 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082F03LogDown - (1 : Rat)) = N3.frac (-59120969011) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1040390658765 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2139902286541 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082F03LogDown + (1 : Rat)) = N3.frac (2139902286541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-59120969011 : Int) * 1099511627776 * (2139902286541 : Int) = (-59120969011 : Int) * 1099511627776 * (2139902286541 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082F03LogDown - (1 : Rat)) / (q11EdgeS005G022082F03LogDown + (1 : Rat))) = N3.frac (-59120969011) (2139902286541) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082F03LogDown = ((q11EdgeS005G022082F03LogDown - (1 : Rat)) / (q11EdgeS005G022082F03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082F03LogDown = N3.frac (-59120969011) (2139902286541) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-59120969011 : Int) * 2139902286541 = (-59120969011 : Int) * 2139902286541 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082F03LogDown = q11EdgeS005G022082F03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082F03LogH0 : Rat := ((6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348 : Rat) / 6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465)
def q11EdgeS005G022082F03LogH1 : Rat := ((508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123 : Rat) / 1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265)
def q11EdgeS005G022082F03LogH2 : Rat := ((66578460846710823467164698561147738247418595068232943065613145012162695693408 : Rat) / 332710797819309197515628795787358876438613610391010564538346795140438618280065)
def q11EdgeS005G022082F03LogH3 : Rat := ((2077154884184847268605248472253393451415773808693599 : Rat) / 14531451802767500052682103475404227869758525759690373)
def q11EdgeS005G022082F03LogH4 : Rat := ((50402457356168597368054580 : Rat) / 453338997798396606904723419)
def q11EdgeS005G022082F03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F03LogP1 : Rat := ((3495288976799622318121 : Rat) / 4579181795943400069744681)
def q11EdgeS005G022082F03LogP2 : Rat := ((12217045031336950723623188519829201724970641 : Rat) / 20968905920299422875443150758159058975120527791761)
def q11EdgeS005G022082F03LogP3 : Rat := ((42702102827096640274281651236795888592505286469263571847087285561 : Rat) / 96020432271084905487915958380190151930335818294663943589710474788005373241)
def q11EdgeS005G022082F03LogP4 : Rat := ((149256189297714875288578595035261378179530259146600062629007859667235644558112311950881 : Rat) / 439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121)
def q11EdgeS005G022082F03LogP5 : Rat := ((521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601 : Rat) / 2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401)
def q11EdgeS005G022082F03LogP6 : Rat := ((1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721 : Rat) / 9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081)
theorem q11EdgeS005G022082F03LogH6_exact : hsum (q11EdgeS005G022082F03LogY ^ 2) 6 0 = q11EdgeS005G022082F03LogH6 := by
  have hBridge1 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge8 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082F03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082F03LogH5_exact : hsum (q11EdgeS005G022082F03LogY ^ 2) 5 1 = q11EdgeS005G022082F03LogH5 := by
  have hBridge1 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge8 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3495288976799622318121 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4579181795943400069744681 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH6)) = q11EdgeS005G022082F03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 5 0 q11EdgeS005G022082F03LogH6 q11EdgeS005G022082F03LogH5 q11EdgeS005G022082F03LogH6_exact hBridge32
theorem q11EdgeS005G022082F03LogH4_exact : hsum (q11EdgeS005G022082F03LogY ^ 2) 4 2 = q11EdgeS005G022082F03LogH4 := by
  have hBridge1 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge8 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogH4 = N3.frac (50402457356168597368054580) (453338997798396606904723419) := by simp only [q11EdgeS005G022082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (50370999755377400767191491 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3495288976799622318121 : Int) * (1 : Int) * (50370999755377400767191491 : Int) = (3495288976799622318121 : Int) * 4579181795943400069744681 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH5) = N3.frac (3495288976799622318121) (50370999755377400767191491) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (50370999755377400767191491 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (453338997798396606904723419 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 50370999755377400767191491 + (3495288976799622318121 : Int) * 9) * (453338997798396606904723419 : Int) = (50402457356168597368054580 : Int) * 9 * 50370999755377400767191491 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH5)) = N3.frac (50402457356168597368054580) (453338997798396606904723419) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (453338997798396606904723419 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (453338997798396606904723419 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (50402457356168597368054580 : Int) * 453338997798396606904723419 = (50402457356168597368054580 : Int) * 453338997798396606904723419 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH5)) = q11EdgeS005G022082F03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 4 1 q11EdgeS005G022082F03LogH5 q11EdgeS005G022082F03LogH4 q11EdgeS005G022082F03LogH5_exact hBridge32
theorem q11EdgeS005G022082F03LogH3_exact : hsum (q11EdgeS005G022082F03LogY ^ 2) 3 3 = q11EdgeS005G022082F03LogH3 := by
  have hBridge1 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge8 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogH3 = N3.frac (2077154884184847268605248472253393451415773808693599) (14531451802767500052682103475404227869758525759690373) := by simp only [q11EdgeS005G022082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F03LogH4 = N3.frac (50402457356168597368054580) (453338997798396606904723419) := by simp only [q11EdgeS005G022082F03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (453338997798396606904723419 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2075921686109642864668871925057746838536932251384339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3495288976799622318121 : Int) * (50402457356168597368054580 : Int) * (2075921686109642864668871925057746838536932251384339 : Int) = (176171153600629133768078170806658982691651044180 : Int) * 4579181795943400069744681 * 453338997798396606904723419 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH4) = N3.frac (176171153600629133768078170806658982691651044180) (2075921686109642864668871925057746838536932251384339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2075921686109642864668871925057746838536932251384339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14531451802767500052682103475404227869758525759690373 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2075921686109642864668871925057746838536932251384339 + (176171153600629133768078170806658982691651044180 : Int) * 7) * (14531451802767500052682103475404227869758525759690373 : Int) = (2077154884184847268605248472253393451415773808693599 : Int) * 7 * 2075921686109642864668871925057746838536932251384339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH4)) = N3.frac (2077154884184847268605248472253393451415773808693599) (14531451802767500052682103475404227869758525759690373) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14531451802767500052682103475404227869758525759690373 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14531451802767500052682103475404227869758525759690373 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2077154884184847268605248472253393451415773808693599 : Int) * 14531451802767500052682103475404227869758525759690373 = (2077154884184847268605248472253393451415773808693599 : Int) * 14531451802767500052682103475404227869758525759690373 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH4)) = q11EdgeS005G022082F03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 3 2 q11EdgeS005G022082F03LogH4 q11EdgeS005G022082F03LogH3 q11EdgeS005G022082F03LogH4_exact hBridge32
theorem q11EdgeS005G022082F03LogH2_exact : hsum (q11EdgeS005G022082F03LogY ^ 2) 2 4 = q11EdgeS005G022082F03LogH2 := by
  have hBridge1 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge8 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogH2 = N3.frac (66578460846710823467164698561147738247418595068232943065613145012162695693408) (332710797819309197515628795787358876438613610391010564538346795140438618280065) := by simp only [q11EdgeS005G022082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F03LogH3 = N3.frac (2077154884184847268605248472253393451415773808693599) (14531451802767500052682103475404227869758525759690373) := by simp only [q11EdgeS005G022082F03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14531451802767500052682103475404227869758525759690373 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (66542159563861839503125759157471775287722722078202112907669359028087723656013 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3495288976799622318121 : Int) * (2077154884184847268605248472253393451415773808693599 : Int) * (66542159563861839503125759157471775287722722078202112907669359028087723656013 : Int) = (7260256569796792807787880735192591939174598006166031588757196814994407479 : Int) * 4579181795943400069744681 * 14531451802767500052682103475404227869758525759690373 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH3) = N3.frac (7260256569796792807787880735192591939174598006166031588757196814994407479) (66542159563861839503125759157471775287722722078202112907669359028087723656013) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (66542159563861839503125759157471775287722722078202112907669359028087723656013 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (332710797819309197515628795787358876438613610391010564538346795140438618280065 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 66542159563861839503125759157471775287722722078202112907669359028087723656013 + (7260256569796792807787880735192591939174598006166031588757196814994407479 : Int) * 5) * (332710797819309197515628795787358876438613610391010564538346795140438618280065 : Int) = (66578460846710823467164698561147738247418595068232943065613145012162695693408 : Int) * 5 * 66542159563861839503125759157471775287722722078202112907669359028087723656013 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH3)) = N3.frac (66578460846710823467164698561147738247418595068232943065613145012162695693408) (332710797819309197515628795787358876438613610391010564538346795140438618280065) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (332710797819309197515628795787358876438613610391010564538346795140438618280065 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (332710797819309197515628795787358876438613610391010564538346795140438618280065 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (66578460846710823467164698561147738247418595068232943065613145012162695693408 : Int) * 332710797819309197515628795787358876438613610391010564538346795140438618280065 = (66578460846710823467164698561147738247418595068232943065613145012162695693408 : Int) * 332710797819309197515628795787358876438613610391010564538346795140438618280065 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH3)) = q11EdgeS005G022082F03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 2 3 q11EdgeS005G022082F03LogH3 q11EdgeS005G022082F03LogH2 q11EdgeS005G022082F03LogH3_exact hBridge32
theorem q11EdgeS005G022082F03LogH1_exact : hsum (q11EdgeS005G022082F03LogY ^ 2) 1 5 = q11EdgeS005G022082F03LogH1 := by
  have hBridge1 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge8 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogH1 = N3.frac (508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123) (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265) := by simp only [q11EdgeS005G022082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F03LogH2 = N3.frac (66578460846710823467164698561147738247418595068232943065613145012162695693408) (332710797819309197515628795787358876438613610391010564538346795140438618280065) := by simp only [q11EdgeS005G022082F03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (332710797819309197515628795787358876438613610391010564538346795140438618280065 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3495288976799622318121 : Int) * (66578460846710823467164698561147738247418595068232943065613145012162695693408 : Int) * (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) = (232710960289793590323838013956097794194298923523159564529974714543045451392446521740171208458646368 : Int) * 4579181795943400069744681 * 332710797819309197515628795787358876438613610391010564538346795140438618280065 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH2) = N3.frac (232710960289793590323838013956097794194298923523159564529974714543045451392446521740171208458646368) (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 + (232710960289793590323838013956097794194298923523159564529974714543045451392446521740171208458646368 : Int) * 3) * (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) = (508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123 : Int) * 3 * 1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH2)) = N3.frac (508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123) (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123 : Int) * 1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 = (508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123 : Int) * 1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH2)) = q11EdgeS005G022082F03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 1 4 q11EdgeS005G022082F03LogH2 q11EdgeS005G022082F03LogH1 q11EdgeS005G022082F03LogH2_exact hBridge32
theorem q11EdgeS005G022082F03LogH0_exact : hsum (q11EdgeS005G022082F03LogY ^ 2) 0 6 = q11EdgeS005G022082F03LogH0 := by
  have hBridge1 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge8 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082F03LogH0 = N3.frac (6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348) (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465) := by simp only [q11EdgeS005G022082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082F03LogH1 = N3.frac (508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123) (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265) := by simp only [q11EdgeS005G022082F03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (3495288976799622318121 : Int) * (508080453856285049126047626596191526180418005715994879084220617804037861129868161969850155549759341123 : Int) * (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) = (1775888009691222290828425128460157213344527323405504594342920954543452452294894609897315552970404119571956357560446863389883 : Int) * 4579181795943400069744681 * 1523543228687985766607171365746706285158671120377415158559071929268484447035427146344329953023902084265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH1) = N3.frac (1775888009691222290828425128460157213344527323405504594342920954543452452294894609897315552970404119571956357560446863389883) (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 + (1775888009691222290828425128460157213344527323405504594342920954543452452294894609897315552970404119571956357560446863389883 : Int) * 1) * (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) = (6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348 : Int) * 1 * 6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH1)) = N3.frac (6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348) (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348 : Int) * 6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 = (6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348 : Int) * 6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082F03LogY ^ 2) * q11EdgeS005G022082F03LogH1)) = q11EdgeS005G022082F03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 0 5 q11EdgeS005G022082F03LogH1 q11EdgeS005G022082F03LogH0 q11EdgeS005G022082F03LogH1_exact hBridge32
theorem q11EdgeS005G022082F03LogP0_exact : (q11EdgeS005G022082F03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F03LogP0 := by
  have hBridge1 : q11EdgeS005G022082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082F03LogP1_exact : (q11EdgeS005G022082F03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F03LogP1 := by
  have hBridge1 : q11EdgeS005G022082F03LogP1 = N3.frac (3495288976799622318121) (4579181795943400069744681) := by simp only [q11EdgeS005G022082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge10 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (3495288976799622318121 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 1 * 4579181795943400069744681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogP0 * (q11EdgeS005G022082F03LogY ^ 2)) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3495288976799622318121 : Int) * 4579181795943400069744681 = (3495288976799622318121 : Int) * 4579181795943400069744681 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F03LogP0 * (q11EdgeS005G022082F03LogY ^ 2)) = q11EdgeS005G022082F03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 0 q11EdgeS005G022082F03LogP0 q11EdgeS005G022082F03LogP1 q11EdgeS005G022082F03LogP0_exact hBridge19
theorem q11EdgeS005G022082F03LogP2_exact : (q11EdgeS005G022082F03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F03LogP2 := by
  have hBridge1 : q11EdgeS005G022082F03LogP2 = N3.frac (12217045031336950723623188519829201724970641) (20968905920299422875443150758159058975120527791761) := by simp only [q11EdgeS005G022082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F03LogP1 = N3.frac (3495288976799622318121) (4579181795943400069744681) := by simp only [q11EdgeS005G022082F03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge10 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge9.trans hBridge8
  have hInt11 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (20968905920299422875443150758159058975120527791761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3495288976799622318121 : Int) * (3495288976799622318121 : Int) * (20968905920299422875443150758159058975120527791761 : Int) = (12217045031336950723623188519829201724970641 : Int) * 4579181795943400069744681 * 4579181795943400069744681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogP1 * (q11EdgeS005G022082F03LogY ^ 2)) = N3.frac (12217045031336950723623188519829201724970641) (20968905920299422875443150758159058975120527791761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (20968905920299422875443150758159058975120527791761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (20968905920299422875443150758159058975120527791761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (12217045031336950723623188519829201724970641 : Int) * 20968905920299422875443150758159058975120527791761 = (12217045031336950723623188519829201724970641 : Int) * 20968905920299422875443150758159058975120527791761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F03LogP1 * (q11EdgeS005G022082F03LogY ^ 2)) = q11EdgeS005G022082F03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 1 q11EdgeS005G022082F03LogP1 q11EdgeS005G022082F03LogP2 q11EdgeS005G022082F03LogP1_exact hBridge19
theorem q11EdgeS005G022082F03LogP3_exact : (q11EdgeS005G022082F03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F03LogP3 := by
  have hBridge1 : q11EdgeS005G022082F03LogP3 = N3.frac (42702102827096640274281651236795888592505286469263571847087285561) (96020432271084905487915958380190151930335818294663943589710474788005373241) := by simp only [q11EdgeS005G022082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F03LogP2 = N3.frac (12217045031336950723623188519829201724970641) (20968905920299422875443150758159058975120527791761) := by simp only [q11EdgeS005G022082F03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge10 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge9.trans hBridge8
  have hInt11 : (20968905920299422875443150758159058975120527791761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (96020432271084905487915958380190151930335818294663943589710474788005373241 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (12217045031336950723623188519829201724970641 : Int) * (3495288976799622318121 : Int) * (96020432271084905487915958380190151930335818294663943589710474788005373241 : Int) = (42702102827096640274281651236795888592505286469263571847087285561 : Int) * 20968905920299422875443150758159058975120527791761 * 4579181795943400069744681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogP2 * (q11EdgeS005G022082F03LogY ^ 2)) = N3.frac (42702102827096640274281651236795888592505286469263571847087285561) (96020432271084905487915958380190151930335818294663943589710474788005373241) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (96020432271084905487915958380190151930335818294663943589710474788005373241 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (96020432271084905487915958380190151930335818294663943589710474788005373241 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (42702102827096640274281651236795888592505286469263571847087285561 : Int) * 96020432271084905487915958380190151930335818294663943589710474788005373241 = (42702102827096640274281651236795888592505286469263571847087285561 : Int) * 96020432271084905487915958380190151930335818294663943589710474788005373241 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F03LogP2 * (q11EdgeS005G022082F03LogY ^ 2)) = q11EdgeS005G022082F03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 2 q11EdgeS005G022082F03LogP2 q11EdgeS005G022082F03LogP3 q11EdgeS005G022082F03LogP2_exact hBridge19
theorem q11EdgeS005G022082F03LogP4_exact : (q11EdgeS005G022082F03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F03LogP4 := by
  have hBridge1 : q11EdgeS005G022082F03LogP4 = N3.frac (149256189297714875288578595035261378179530259146600062629007859667235644558112311950881) (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121) := by simp only [q11EdgeS005G022082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F03LogP3 = N3.frac (42702102827096640274281651236795888592505286469263571847087285561) (96020432271084905487915958380190151930335818294663943589710474788005373241) := by simp only [q11EdgeS005G022082F03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge10 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge9.trans hBridge8
  have hInt11 : (96020432271084905487915958380190151930335818294663943589710474788005373241 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (42702102827096640274281651236795888592505286469263571847087285561 : Int) * (3495288976799622318121 : Int) * (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 : Int) = (149256189297714875288578595035261378179530259146600062629007859667235644558112311950881 : Int) * 96020432271084905487915958380190151930335818294663943589710474788005373241 * 4579181795943400069744681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogP3 * (q11EdgeS005G022082F03LogY ^ 2)) = N3.frac (149256189297714875288578595035261378179530259146600062629007859667235644558112311950881) (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (149256189297714875288578595035261378179530259146600062629007859667235644558112311950881 : Int) * 439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 = (149256189297714875288578595035261378179530259146600062629007859667235644558112311950881 : Int) * 439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F03LogP3 * (q11EdgeS005G022082F03LogY ^ 2)) = q11EdgeS005G022082F03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 3 q11EdgeS005G022082F03LogP3 q11EdgeS005G022082F03LogP4 q11EdgeS005G022082F03LogP3_exact hBridge19
theorem q11EdgeS005G022082F03LogP5_exact : (q11EdgeS005G022082F03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F03LogP5 := by
  have hBridge1 : q11EdgeS005G022082F03LogP5 = N3.frac (521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601) (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401) := by simp only [q11EdgeS005G022082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F03LogP4 = N3.frac (149256189297714875288578595035261378179530259146600062629007859667235644558112311950881) (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121) := by simp only [q11EdgeS005G022082F03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge10 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge9.trans hBridge8
  have hInt11 : (439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (149256189297714875288578595035261378179530259146600062629007859667235644558112311950881 : Int) * (3495288976799622318121 : Int) * (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 : Int) = (521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601 : Int) * 439695015494368186611016267170766604663397148738070752830900989687874299288723563158536782979481121 * 4579181795943400069744681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogP4 * (q11EdgeS005G022082F03LogY ^ 2)) = N3.frac (521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601) (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601 : Int) * 2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 = (521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601 : Int) * 2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F03LogP4 * (q11EdgeS005G022082F03LogY ^ 2)) = q11EdgeS005G022082F03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 4 q11EdgeS005G022082F03LogP4 q11EdgeS005G022082F03LogP5 q11EdgeS005G022082F03LogP4_exact hBridge19
theorem q11EdgeS005G022082F03LogP6_exact : (q11EdgeS005G022082F03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F03LogP6 := by
  have hBridge1 : q11EdgeS005G022082F03LogP6 = N3.frac (1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721) (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081) := by simp only [q11EdgeS005G022082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082F03LogP5 = N3.frac (521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601) (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401) := by simp only [q11EdgeS005G022082F03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge10 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge9.trans hBridge8
  have hInt11 : (2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (521693513171420565667529141522675061426676068608591599517748954967334823183667981105304778365890157108214601 : Int) * (3495288976799622318121 : Int) * (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 : Int) = (1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721 : Int) * 2013443410718862033440103977270829810451292180831619052606448988693165928843881471517168716931821218567735040221540329667401 * 4579181795943400069744681 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082F03LogP5 * (q11EdgeS005G022082F03LogY ^ 2)) = N3.frac (1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721) (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721 : Int) * 9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 = (1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721 : Int) * 9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082F03LogP5 * (q11EdgeS005G022082F03LogY ^ 2)) = q11EdgeS005G022082F03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03LogY ^ 2) 5 q11EdgeS005G022082F03LogP5 q11EdgeS005G022082F03LogP6 q11EdgeS005G022082F03LogP5_exact hBridge19
def q11EdgeS005G022082F03LogPositive : QI := ⟨((1493861858965 : Rat) / 549755813888), ((746930929483 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082F03LogPositive_exact : logPos q11EdgeS005G022082F03LogArgument q11EdgeS005G022082F03LogK = q11EdgeS005G022082F03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082F03LogArgument q11EdgeS005G022082F03LogK q11EdgeS005G022082F03LogDown q11EdgeS005G022082F03LogUp q11EdgeS005G022082F03LogY q11EdgeS005G022082F03LogH0 q11EdgeS005G022082F03LogP6 q11EdgeS005G022082F03LogPositive
    q11EdgeS005G022082F03LogDown_exact q11EdgeS005G022082F03LogUp_exact q11EdgeS005G022082F03LogY_exact q11EdgeS005G022082F03LogH0_exact q11EdgeS005G022082F03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F03LogDown = N3.frac (1040390658765) (1099511627776) := by simp only [q11EdgeS005G022082F03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F03LogUp = N3.frac (520195329383) (549755813888) := by simp only [q11EdgeS005G022082F03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F03LogY = N3.frac (-59120969011) (2139902286541) := by simp only [q11EdgeS005G022082F03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082F03LogH0 = N3.frac (6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348) (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465) := by simp only [q11EdgeS005G022082F03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F03LogP6 = N3.frac (1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721) (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081) := by simp only [q11EdgeS005G022082F03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1040390658765 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082F03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2139902286541 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-59120969011 : Int) * 1 < (0 : Int) * 2139902286541 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082F03LogY) = N3.frac (59120969011) (2139902286541) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-59120969011) (2139902286541))
  have hInt18 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-59120969011 : Int) * (6978357306150548168160788706371885450427071933904965521875688666776363395896344193416886919721730926456773870725197689160934348 : Int) * (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 : Int) = (-412567246044611997950496805974731017956340696519863306837836032262769285596062489627189561784959698846331248042178932677732410179913489828 : Int) * 2139902286541 * 6976581418140856945869960281243425293213727406581560017281345745821819943444049298806989604168760522337201914367637242297544465 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0) = N3.frac (-412567246044611997950496805974731017956340696519863306837836032262769285596062489627189561784959698846331248042178932677732410179913489828) (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-412567246044611997950496805974731017956340696519863306837836032262769285596062489627189561784959698846331248042178932677732410179913489828 : Int) * (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 : Int) = (-825134492089223995900993611949462035912681393039726613675672064525538571192124979254379123569919397692662496084357865355464820359826979656 : Int) * 1 * 14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) = N3.frac (-825134492089223995900993611949462035912681393039726613675672064525538571192124979254379123569919397692662496084357865355464820359826979656) (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (19729735194337196864001348710058121951604395147327938653232194311103811080295784846519639171411931727644887251120641955905937591667632741320693902630265363813821 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (59120969011 : Int) * (1823469585855934877788218448688632754157466203233664664129151692456195532629489426748840331341446995254401751660066021103159084721 : Int) * (19729735194337196864001348710058121951604395147327938653232194311103811080295784846519639171411931727644887251120641955905937591667632741320693902630265363813821 : Int) = (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931 : Int) * 2139902286541 * 9219923413526003540744748190112084950010543233455022704682987112744415775768303427958012386032212980589086593752041119454219483946520724687718844081 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) = N3.frac (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931) (19729735194337196864001348710058121951604395147327938653232194311103811080295784846519639171411931727644887251120641955905937591667632741320693902630265363813821) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2139902286541 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-59120969011 : Int) * (-59120969011 : Int) * (4579181795943400069744681 : Int) = (3495288976799622318121 : Int) * 2139902286541 * 2139902286541 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) = N3.frac (3495288976799622318121) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082F03LogY ^ 2) = (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogY) := pow_two q11EdgeS005G022082F03LogY
  have hBridge39 : (q11EdgeS005G022082F03LogY ^ 2) = N3.frac (3495288976799622318121) (4579181795943400069744681) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4579181795943400069744681 - (3495288976799622318121 : Int) * 1) * (4579181795943400069744681 : Int) = (4575686506966600447426560 : Int) * 1 * 4579181795943400069744681 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2)) = N3.frac (4575686506966600447426560) (4579181795943400069744681) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (19729735194337196864001348710058121951604395147327938653232194311103811080295784846519639171411931727644887251120641955905937591667632741320693902630265363813821 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4579181795943400069744681 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (19714675489566131964210416050327572309470663695707879994671192049394216037908304552246447528581548645271622943454009956451674131102695784404422043348711201832960 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4575686506966600447426560 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931 : Int) * 4579181795943400069744681 * (19714675489566131964210416050327572309470663695707879994671192049394216037908304552246447528581548645271622943454009956451674131102695784404422043348711201832960 : Int) = (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931 : Int) * 19729735194337196864001348710058121951604395147327938653232194311103811080295784846519639171411931727644887251120641955905937591667632741320693902630265363813821 * (4575686506966600447426560 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))) = N3.frac (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931) (19714675489566131964210416050327572309470663695707879994671192049394216037908304552246447528581548645271622943454009956451674131102695784404422043348711201832960) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (19714675489566131964210416050327572309470663695707879994671192049394216037908304552246447528581548645271622943454009956451674131102695784404422043348711201832960 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931 : Int) * (9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 : Int) = (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931 : Int) * 1 * 19714675489566131964210416050327572309470663695707879994671192049394216037908304552246447528581548645271622943454009956451674131102695784404422043348711201832960 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2)))) = N3.frac (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931) (9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge61 : (q11EdgeS005G022082F03LogK : Rat) = (4 : Rat) := by simp only [q11EdgeS005G022082F03LogK, Int.cast_ofNat]
  have hBridge62 : (q11EdgeS005G022082F03LogK : Rat) = N3.frac (4) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (4 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082F03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((520195329383 : Int) * 1099511627776 - (1040390658765 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082F03LogUp - q11EdgeS005G022082F03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1040390658765 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1040390658765 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1040390658765 : Int) = (1 : Int) * 1099511627776 * (1040390658765 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F03LogUp - q11EdgeS005G022082F03LogDown) / q11EdgeS005G022082F03LogDown) = N3.frac (1) (1040390658765) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (253005002116098693540700339312537177971540184094917793264946964633892439153156575087162743283463207614319161107659794441129818015817929233190082889641793756856320 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-825134492089223995900993611949462035912681393039726613675672064525538571192124979254379123569919397692662496084357865355464820359826979656 : Int) * 9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 - (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931 : Int) * 14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565) * (253005002116098693540700339312537177971540184094917793264946964633892439153156575087162743283463207614319161107659794441129818015817929233190082889641793756856320 : Int) = (-13983543562538523540900732153258280000313388063951764872684482594573703894626817167622232081849973379902985499872111743224895852650598597079607634226115997110797 : Int) * 14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 * 9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) = N3.frac (-13983543562538523540900732153258280000313388063951764872684482594573703894626817167622232081849973379902985499872111743224895852650598597079607634226115997110797) (253005002116098693540700339312537177971540184094917793264946964633892439153156575087162743283463207614319161107659794441129818015817929233190082889641793756856320) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (4 : Int) * (693147180559945309417 : Int) * (250000000000000000000 : Int) = (693147180559945309417 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082F03LogK : Rat) * L2.lo) = N3.frac (693147180559945309417) (250000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (253005002116098693540700339312537177971540184094917793264946964633892439153156575087162743283463207614319161107659794441129818015817929233190082889641793756856320 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (250000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (24128437244043225626058610850576131627229708108417300535673805678738826670947701939312242821070023309165874586835841602433187295514862941092499054874591232000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-13983543562538523540900732153258280000313388063951764872684482594573703894626817167622232081849973379902985499872111743224895852650598597079607634226115997110797 : Int) * 250000000000000000000 + (693147180559945309417 : Int) * 253005002116098693540700339312537177971540184094917793264946964633892439153156575087162743283463207614319161107659794441129818015817929233190082889641793756856320) * (24128437244043225626058610850576131627229708108417300535673805678738826670947701939312242821070023309165874586835841602433187295514862941092499054874591232000000000000000000000 : Int) = (65564658353310461173302877461536645635714863217420671202975367196586005180624092786762487631593057891516667211039462298073967535218733189425444730827240777223669545232929598851 : Int) * 253005002116098693540700339312537177971540184094917793264946964633892439153156575087162743283463207614319161107659794441129818015817929233190082889641793756856320 * 250000000000000000000 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) + ((q11EdgeS005G022082F03LogK : Rat) * L2.lo)) = N3.frac (65564658353310461173302877461536645635714863217420671202975367196586005180624092786762487631593057891516667211039462298073967535218733189425444730827240777223669545232929598851) (24128437244043225626058610850576131627229708108417300535673805678738826670947701939312242821070023309165874586835841602433187295514862941092499054874591232000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-825134492089223995900993611949462035912681393039726613675672064525538571192124979254379123569919397692662496084357865355464820359826979656 : Int) * 9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 + (107805288877889729820151335125819150646503140815657316599945300511420938559544683743570343709424659866334550021238881039853940281993364580931 : Int) * 14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565) * (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 : Int) = (-41950630687615570606100181972579821608636858582479145418491964098109884927488875224107871707380038843199123568364937610259166854681008111101316099251369845869017 : Int) * 14929202528919072195680309872277657219570968647553358253387175235989695494145916397017004797393547147391231881983309414884143040923118545565 * 9857337744783065982105208025163786154735331847853939997335596024697108018954152276123223764290774322635811471727004978225837065551347892202211021674355600916480 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) = N3.frac (-41950630687615570606100181972579821608636858582479145418491964098109884927488875224107871707380038843199123568364937610259166854681008111101316099251369845869017) (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1040390658765 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-41950630687615570606100181972579821608636858582479145418491964098109884927488875224107871707380038843199123568364937610259166854681008111101316099251369845869017 : Int) * 1040390658765 + (1 : Int) * 759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960) * (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 : Int) = (-41950630686886022527257098204417860724042187935984646130401988357087795269298404689390940631089044353619826674760193843216085234146664544995707181308952655841753 : Int) * 759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 * 1040390658765 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) + ((q11EdgeS005G022082F03LogUp - q11EdgeS005G022082F03LogDown) / q11EdgeS005G022082F03LogDown)) = N3.frac (-41950630686886022527257098204417860724042187935984646130401988357087795269298404689390940631089044353619826674760193843216085234146664544995707181308952655841753) (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (4 : Int) * (693147180559945309418 : Int) * (125000000000000000000 : Int) = (346573590279972654709 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082F03LogK : Rat) * L2.hi) = N3.frac (346573590279972654709) (125000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (125000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (72385311732129676878175832551728394881689124325251901607021417036216480012843105817936728463210069927497623760507524807299561886544588823277497164623773696000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-41950630686886022527257098204417860724042187935984646130401988357087795269298404689390940631089044353619826674760193843216085234146664544995707181308952655841753 : Int) * 125000000000000000000 + (346573590279972654709 : Int) * 759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960) * (72385311732129676878175832551728394881689124325251901607021417036216480012843105817936728463210069927497623760507524807299561886544588823277497164623773696000000000000000000000 : Int) = (196693975060000958648319082202338948786053355476353075641941347183379491708956153099846871548448412212065172945856586116579693767870197292765228992435107731135512781766951860087 : Int) * 759015006348296080622101017937611533914620552284753379794840893901677317459469725261488229850389622842957483322979383323389454047453787699570248668925381270568960 * 125000000000000000000 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) + ((q11EdgeS005G022082F03LogUp - q11EdgeS005G022082F03LogDown) / q11EdgeS005G022082F03LogDown)) + ((q11EdgeS005G022082F03LogK : Rat) * L2.hi)) = N3.frac (196693975060000958648319082202338948786053355476353075641941347183379491708956153099846871548448412212065172945856586116579693767870197292765228992435107731135512781766951860087) (72385311732129676878175832551728394881689124325251901607021417036216480012843105817936728463210069927497623760507524807299561886544588823277497164623773696000000000000000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (24128437244043225626058610850576131627229708108417300535673805678738826670947701939312242821070023309165874586835841602433187295514862941092499054874591232000000000000000000000 : Nat) := by decide +kernel
  have hInt114 : (2987723717930 : Int) * 24128437244043225626058610850576131627229708108417300535673805678738826670947701939312242821070023309165874586835841602433187295514862941092499054874591232000000000000000000000 ≤ (65564658353310461173302877461536645635714863217420671202975367196586005180624092786762487631593057891516667211039462298073967535218733189425444730827240777223669545232929598851 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (65564658353310461173302877461536645635714863217420671202975367196586005180624092786762487631593057891516667211039462298073967535218733189425444730827240777223669545232929598851 : Int) * 1099511627776 < ((2987723717930 : Int)+1) * 24128437244043225626058610850576131627229708108417300535673805678738826670947701939312242821070023309165874586835841602433187295514862941092499054874591232000000000000000000000 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) + ((q11EdgeS005G022082F03LogK : Rat) * L2.lo))) = N3.frac (2987723717930) 1099511627776 := root129_rdn_cert (2987723717930 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (72385311732129676878175832551728394881689124325251901607021417036216480012843105817936728463210069927497623760507524807299561886544588823277497164623773696000000000000000000000 : Nat) := by decide +kernel
  have hInt118 : ((2987723717932 : Int)-1) * 72385311732129676878175832551728394881689124325251901607021417036216480012843105817936728463210069927497623760507524807299561886544588823277497164623773696000000000000000000000 < (196693975060000958648319082202338948786053355476353075641941347183379491708956153099846871548448412212065172945856586116579693767870197292765228992435107731135512781766951860087 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (196693975060000958648319082202338948786053355476353075641941347183379491708956153099846871548448412212065172945856586116579693767870197292765228992435107731135512781766951860087 : Int) * 1099511627776 ≤ (2987723717932 : Int) * 72385311732129676878175832551728394881689124325251901607021417036216480012843105817936728463210069927497623760507524807299561886544588823277497164623773696000000000000000000000 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) + ((q11EdgeS005G022082F03LogUp - q11EdgeS005G022082F03LogDown) / q11EdgeS005G022082F03LogDown)) + ((q11EdgeS005G022082F03LogK : Rat) * L2.hi))) = N3.frac (2987723717932) 1099511627776 := root129_rup_cert (2987723717932 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082F03LogPositive.lo = N3.frac (1493861858965) (549755813888) := by simp only [q11EdgeS005G022082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082F03LogPositive.hi = N3.frac (746930929483) (274877906944) := by simp only [q11EdgeS005G022082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (2987723717930 : Int) * 549755813888 = (1493861858965 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) + ((q11EdgeS005G022082F03LogK : Rat) * L2.lo))) = q11EdgeS005G022082F03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (2987723717932 : Int) * 274877906944 = (746930929483 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082F03LogY * q11EdgeS005G022082F03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082F03LogY) * q11EdgeS005G022082F03LogP6) / ((1 : Rat) - (q11EdgeS005G022082F03LogY ^ 2))))) + ((q11EdgeS005G022082F03LogUp - q11EdgeS005G022082F03LogDown) / q11EdgeS005G022082F03LogDown)) + ((q11EdgeS005G022082F03LogK : Rat) * L2.hi))) = q11EdgeS005G022082F03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082F03LogValue : QI := ⟨((1493861858965 : Rat) / 549755813888), ((746930929483 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082F03LogValue_exact : logI q11EdgeS005G022082F03LogArgument = q11EdgeS005G022082F03LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082F03LogArgument q11EdgeS005G022082F03LogK q11EdgeS005G022082F03LogPositive q11EdgeS005G022082F03LogValue q11EdgeS005G022082F03LogK_exact q11EdgeS005G022082F03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F03LogArgument = N3.frac (49164365998053884563424414320806217296854361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082F03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (49164365998053884563424414320806217296854361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082F03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F03LogPositive.lo = N3.frac (1493861858965) (549755813888) := by simp only [q11EdgeS005G022082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082F03LogPositive.hi = N3.frac (746930929483) (274877906944) := by simp only [q11EdgeS005G022082F03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082F03LogValue.lo = N3.frac (1493861858965) (549755813888) := by simp only [q11EdgeS005G022082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082F03LogValue.hi = N3.frac (746930929483) (274877906944) := by simp only [q11EdgeS005G022082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1493861858965 : Int) * 549755813888 = (1493861858965 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082F03LogPositive.lo = q11EdgeS005G022082F03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (746930929483 : Int) * 274877906944 = (746930929483 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082F03LogPositive.hi = q11EdgeS005G022082F03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082F03AtanMagnitude : Rat := ((21294223568304639461 : Rat) / 4867243287500000000)
def q11EdgeS005G022082F03AtanReduced : Rat := ((4867243287500000000 : Rat) / 21294223568304639461)
def q11EdgeS005G022082F03AtanRatio : Rat := ((-1825250418304639461 : Rat) / 90044137560718557844)
def q11EdgeS005G022082F03AtanDown : Rat := ((-22287781447 : Rat) / 1099511627776)
def q11EdgeS005G022082F03AtanUp : Rat := ((-11143890723 : Rat) / 549755813888)
def q11EdgeS005G022082F03AtanIndex : Nat := 1
theorem q11EdgeS005G022082F03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082F03AtanArgument = q11EdgeS005G022082F03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082F03AtanArgument = N3.frac (21294223568304639461) (4867243287500000000) := by simp only [q11EdgeS005G022082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4867243287500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 4867243287500000000 ≤ (21294223568304639461 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G022082F03AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082F03AtanMagnitude = N3.frac (21294223568304639461) (4867243287500000000) := by simp only [q11EdgeS005G022082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (4867243287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4867243287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21294223568304639461 : Int) * 4867243287500000000 = (21294223568304639461 : Int) * 4867243287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F03AtanArgument = q11EdgeS005G022082F03AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082F03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082F03AtanMagnitude = q11EdgeS005G022082F03AtanReduced := by
  have hBridge1 : q11EdgeS005G022082F03AtanMagnitude = N3.frac (21294223568304639461) (4867243287500000000) := by simp only [q11EdgeS005G022082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (4867243287500000000 : Int) := by decide +kernel
  have hInt5 : (1 : Int) * 4867243287500000000 < (21294223568304639461 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) < q11EdgeS005G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge1] using N3.lt hInt3 hInt4 hInt5
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4867243287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) * 4867243287500000000 * (21294223568304639461 : Int) = (4867243287500000000 : Int) * 1 * (21294223568304639461 : Int) := by decide +kernel
  have hBridge12 : ((1 : Rat) / q11EdgeS005G022082F03AtanMagnitude) = N3.frac (4867243287500000000) (21294223568304639461) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge1).trans (N3.div hInt7 hInt10 hInt8 hInt9 hInt11)
  have hBridge13 : q11EdgeS005G022082F03AtanReduced = N3.frac (4867243287500000000) (21294223568304639461) := by simp only [q11EdgeS005G022082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt14 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (4867243287500000000 : Int) * 21294223568304639461 = (4867243287500000000 : Int) * 21294223568304639461 := by decide +kernel
  have hBridge17 : ((1 : Rat) / q11EdgeS005G022082F03AtanMagnitude) = q11EdgeS005G022082F03AtanReduced := by simpa only [hBridge12, hBridge13] using N3.eq hInt14 hInt15 hInt16
  simp only [q11AtanPArg082, if_pos hBridge6]; exact hBridge17
theorem q11EdgeS005G022082F03AtanIndex_exact : atIdx q11EdgeS005G022082F03AtanReduced = q11EdgeS005G022082F03AtanIndex := by
  have hBridge1 : q11EdgeS005G022082F03AtanReduced = N3.frac (4867243287500000000) (21294223568304639461) := by simp only [q11EdgeS005G022082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (21294223568304639461 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 21294223568304639461 ≤ (4867243287500000000 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082F03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (21294223568304639461 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (4867243287500000000 : Int) * 8 < (3 : Int) * 21294223568304639461 := by decide +kernel
  have hBridge25 : q11EdgeS005G022082F03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G022082F03AtanIndex]
theorem q11EdgeS005G022082F03AtanRatio_exact : (q11EdgeS005G022082F03AtanReduced - (q11EdgeS005G022082F03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082F03AtanReduced * ((q11EdgeS005G022082F03AtanIndex : Rat) / 4)) = q11EdgeS005G022082F03AtanRatio := by
  have hBridge1 : q11EdgeS005G022082F03AtanReduced = N3.frac (4867243287500000000) (21294223568304639461) := by simp only [q11EdgeS005G022082F03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G022082F03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082F03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G022082F03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (85176894273218557844 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((4867243287500000000 : Int) * 4 - (1 : Int) * 21294223568304639461) * (85176894273218557844 : Int) = (-1825250418304639461 : Int) * 21294223568304639461 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082F03AtanReduced - ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1825250418304639461) (85176894273218557844) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4867243287500000000 : Int) * (1 : Int) * (21294223568304639461 : Int) = (1216810821875000000 : Int) * 21294223568304639461 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082F03AtanReduced * ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat))) = N3.frac (1216810821875000000) (21294223568304639461) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 21294223568304639461 + (1216810821875000000 : Int) * 1) * (21294223568304639461 : Int) = (22511034390179639461 : Int) * 1 * 21294223568304639461 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082F03AtanReduced * ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (22511034390179639461) (21294223568304639461) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (85176894273218557844 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (21294223568304639461 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (90044137560718557844 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (22511034390179639461 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1825250418304639461 : Int) * 21294223568304639461 * (90044137560718557844 : Int) = (-1825250418304639461 : Int) * 85176894273218557844 * (22511034390179639461 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082F03AtanReduced - ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F03AtanReduced * ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-1825250418304639461) (90044137560718557844) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082F03AtanRatio = N3.frac (-1825250418304639461) (90044137560718557844) := by simp only [q11EdgeS005G022082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (90044137560718557844 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (90044137560718557844 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-1825250418304639461 : Int) * 90044137560718557844 = (-1825250418304639461 : Int) * 90044137560718557844 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082F03AtanReduced - ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082F03AtanReduced * ((q11EdgeS005G022082F03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082F03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082F03AtanDown_exact : rdn q11EdgeS005G022082F03AtanRatio = q11EdgeS005G022082F03AtanDown := by
  have hBridge1 : q11EdgeS005G022082F03AtanRatio = N3.frac (-1825250418304639461) (90044137560718557844) := by simp only [q11EdgeS005G022082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (90044137560718557844 : Nat) := by decide +kernel
  have hInt3 : (-22287781447 : Int) * 90044137560718557844 ≤ (-1825250418304639461 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1825250418304639461 : Int) * 1099511627776 < ((-22287781447 : Int)+1) * 90044137560718557844 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082F03AtanRatio) = N3.frac (-22287781447) 1099511627776 := root129_rdn_cert (-22287781447 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22287781447 : Int) * 1099511627776 = (-22287781447 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082F03AtanRatio) = q11EdgeS005G022082F03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082F03AtanUp_exact : rup q11EdgeS005G022082F03AtanRatio = q11EdgeS005G022082F03AtanUp := by
  have hBridge1 : q11EdgeS005G022082F03AtanRatio = N3.frac (-1825250418304639461) (90044137560718557844) := by simp only [q11EdgeS005G022082F03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (90044137560718557844 : Nat) := by decide +kernel
  have hInt3 : ((-22287781446 : Int)-1) * 90044137560718557844 < (-1825250418304639461 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-1825250418304639461 : Int) * 1099511627776 ≤ (-22287781446 : Int) * 90044137560718557844 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082F03AtanRatio) = N3.frac (-22287781446) 1099511627776 := root129_rup_cert (-22287781446 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082F03AtanUp = N3.frac (-11143890723) (549755813888) := by simp only [q11EdgeS005G022082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-22287781446 : Int) * 549755813888 = (-11143890723 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082F03AtanRatio) = q11EdgeS005G022082F03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082F03AtanH0 : Rat := ((8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173 : Rat) / (3465 * 2 ^ 400))
def q11EdgeS005G022082F03AtanH1 : Rat := ((2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363 : Rat) / (3465 * 2 ^ 320))
def q11EdgeS005G022082F03AtanH2 : Rat := ((1224065763708672651943675551830460495468144386123364193793991767145831822613 : Rat) / (3465 * 2 ^ 240))
def q11EdgeS005G022082F03AtanH3 : Rat := ((144642436977654407462593334060525717722550767931359 : Rat) / (693 * 2 ^ 160))
def q11EdgeS005G022082F03AtanH4 : Rat := ((13293713308944457785043655 : Rat) / (99 * 2 ^ 80))
def q11EdgeS005G022082F03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082F03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082F03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082F03AtanP1 : Rat := ((496745201829237413809 : Rat) / (1 * 2 ^ 80))
def q11EdgeS005G022082F03AtanP2 : Rat := ((246755795540369813286178449678638703888481 : Rat) / (1 * 2 ^ 160))
def q11EdgeS005G022082F03AtanP3 : Rat := ((122574757458235044251453824132366593585846381893856736385434129 : Rat) / (1 * 2 ^ 240))
def q11EdgeS005G022082F03AtanP4 : Rat := ((60888422632760791034864586835579335548393359084820846529008013507375396749684487361 : Rat) / (1 * 2 ^ 320))
def q11EdgeS005G022082F03AtanP5 : Rat := ((30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049 : Rat) / (1 * 2 ^ 400))
def q11EdgeS005G022082F03AtanP6 : Rat := ((15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641 : Rat) / (1 * 2 ^ 480))
theorem q11EdgeS005G022082F03AtanH6_exact : hsum (-q11EdgeS005G022082F03AtanDown ^ 2) 6 0 = q11EdgeS005G022082F03AtanH6 := by
  have hBridge1 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge8 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (-496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082F03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082F03AtanH5_exact : hsum (-q11EdgeS005G022082F03AtanDown ^ 2) 5 1 = q11EdgeS005G022082F03AtanH5 := by
  have hBridge1 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge8 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (-496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082F03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-496745201829237413809 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH6)) = q11EdgeS005G022082F03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F03AtanDown ^ 2) 5 0 q11EdgeS005G022082F03AtanH6 q11EdgeS005G022082F03AtanH5 q11EdgeS005G022082F03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_c47614bac5c17811 : q11EdgeS005G022082F03AtanH4 = N3.frac (13293713308944457785043655) (((99 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanH4_exact : hsum (-q11EdgeS005G022082F03AtanDown ^ 2) 4 2 = q11EdgeS005G022082F03AtanH4 := by
  have hBridge1 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge8 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (-496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F03AtanH4 = N3.frac (13293713308944457785043655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c47614bac5c17811
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082F03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-496745201829237413809 : Int) * (1 : Int) * (((11 * 2 ^ 80 : Nat) : Int) : Int) = (-496745201829237413809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH5) = N3.frac (-496745201829237413809) (((11 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 80 : Nat) : Int) + (-496745201829237413809 : Int) * 9) * (((99 * 2 ^ 80 : Nat) : Int) : Int) = (13293713308944457785043655 : Int) * 9 * ((11 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH5)) = N3.frac (13293713308944457785043655) (((99 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (13293713308944457785043655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) = (13293713308944457785043655 : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH5)) = q11EdgeS005G022082F03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F03AtanDown ^ 2) 4 1 q11EdgeS005G022082F03AtanH5 q11EdgeS005G022082F03AtanH4 q11EdgeS005G022082F03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_cf6bee4de4b6578e : q11EdgeS005G022082F03AtanH3 = N3.frac (144642436977654407462593334060525717722550767931359) (((693 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanH3_exact : hsum (-q11EdgeS005G022082F03AtanDown ^ 2) 3 3 = q11EdgeS005G022082F03AtanH3 := by
  have hBridge1 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge8 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (-496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F03AtanH3 = N3.frac (144642436977654407462593334060525717722550767931359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf6bee4de4b6578e
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F03AtanH4 = N3.frac (13293713308944457785043655) (((99 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_c47614bac5c17811
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-496745201829237413809 : Int) * (13293713308944457785043655 : Int) * (((99 * 2 ^ 160 : Nat) : Int) : Int) = (-6603588300711634224494911198043031912364831895 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((99 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH4) = N3.frac (-6603588300711634224494911198043031912364831895) (((99 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 160 : Nat) : Int) + (-6603588300711634224494911198043031912364831895 : Int) * 7) * (((693 * 2 ^ 160 : Nat) : Int) : Int) = (144642436977654407462593334060525717722550767931359 : Int) * 7 * ((99 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH4)) = N3.frac (144642436977654407462593334060525717722550767931359) (((693 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (144642436977654407462593334060525717722550767931359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) = (144642436977654407462593334060525717722550767931359 : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH4)) = q11EdgeS005G022082F03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F03AtanDown ^ 2) 3 2 q11EdgeS005G022082F03AtanH4 q11EdgeS005G022082F03AtanH3 q11EdgeS005G022082F03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_5f1a69bf2d9918bb : q11EdgeS005G022082F03AtanH2 = N3.frac (1224065763708672651943675551830460495468144386123364193793991767145831822613) (((3465 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanH2_exact : hsum (-q11EdgeS005G022082F03AtanDown ^ 2) 2 4 = q11EdgeS005G022082F03AtanH2 := by
  have hBridge1 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge8 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (-496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F03AtanH2 = N3.frac (1224065763708672651943675551830460495468144386123364193793991767145831822613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f1a69bf2d9918bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F03AtanH3 = N3.frac (144642436977654407462593334060525717722550767931359) (((693 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_cf6bee4de4b6578e
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-496745201829237413809 : Int) * (144642436977654407462593334060525717722550767931359 : Int) * (((693 * 2 ^ 240 : Nat) : Int) : Int) = (-71850436549537691509923236876407200060390882287948836856266069990736431 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((693 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH3) = N3.frac (-71850436549537691509923236876407200060390882287948836856266069990736431) (((693 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 240 : Nat) : Int) + (-71850436549537691509923236876407200060390882287948836856266069990736431 : Int) * 5) * (((3465 * 2 ^ 240 : Nat) : Int) : Int) = (1224065763708672651943675551830460495468144386123364193793991767145831822613 : Int) * 5 * ((693 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH3)) = N3.frac (1224065763708672651943675551830460495468144386123364193793991767145831822613) (((3465 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (1224065763708672651943675551830460495468144386123364193793991767145831822613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) = (1224065763708672651943675551830460495468144386123364193793991767145831822613 : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH3)) = q11EdgeS005G022082F03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F03AtanDown ^ 2) 2 3 q11EdgeS005G022082F03AtanH3 q11EdgeS005G022082F03AtanH2 q11EdgeS005G022082F03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_87f5fb19ed048499 : q11EdgeS005G022082F03AtanH1 = N3.frac (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363) (((3465 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanH1_exact : hsum (-q11EdgeS005G022082F03AtanDown ^ 2) 1 5 = q11EdgeS005G022082F03AtanH1 := by
  have hBridge1 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge8 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (-496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F03AtanH1 = N3.frac (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87f5fb19ed048499
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F03AtanH2 = N3.frac (1224065763708672651943675551830460495468144386123364193793991767145831822613) (((3465 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_5f1a69bf2d9918bb
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-496745201829237413809 : Int) * (1224065763708672651943675551830460495468144386123364193793991767145831822613 : Int) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (-608048794845724230162882351074747128477554969473416972735539824255563445746738344150656964662917 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH2) = N3.frac (-608048794845724230162882351074747128477554969473416972735539824255563445746738344150656964662917) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) + (-608048794845724230162882351074747128477554969473416972735539824255563445746738344150656964662917 : Int) * 3) * (((3465 * 2 ^ 320 : Nat) : Int) : Int) = (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363 : Int) * 3 * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH2)) = N3.frac (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363) (((3465 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) = (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363 : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH2)) = q11EdgeS005G022082F03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F03AtanDown ^ 2) 1 4 q11EdgeS005G022082F03AtanH2 q11EdgeS005G022082F03AtanH1 q11EdgeS005G022082F03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_8c376a7fd92b16bb : q11EdgeS005G022082F03AtanH0 = N3.frac (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173) (((3465 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanH0_exact : hsum (-q11EdgeS005G022082F03AtanDown ^ 2) 0 6 = q11EdgeS005G022082F03AtanH0 := by
  have hBridge1 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge6 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge8 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (-496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082F03AtanH0 = N3.frac (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c376a7fd92b16bb
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082F03AtanH1 = N3.frac (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363) (((3465 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_87f5fb19ed048499
  have hInt20 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-496745201829237413809 : Int) * (2466456977693805420936087188274757945237646168352460532316097517210408219830893096932370553447082363 : Int) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (-1225200669187640295731759846829775042618120285689463402521139450921829364522953957754908233001501880388114551830736550667 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((3465 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH1) = N3.frac (-1225200669187640295731759846829775042618120285689463402521139450921829364522953957754908233001501880388114551830736550667) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) + (-1225200669187640295731759846829775042618120285689463402521139450921829364522953957754908233001501880388114551830736550667 : Int) * 1) * (((3465 * 2 ^ 400 : Nat) : Int) : Int) = (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173 : Int) * 1 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH1)) = N3.frac (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173) (((3465 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) = (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173 : Int) * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082F03AtanDown ^ 2)) * q11EdgeS005G022082F03AtanH1)) = q11EdgeS005G022082F03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082F03AtanDown ^ 2) 0 5 q11EdgeS005G022082F03AtanH1 q11EdgeS005G022082F03AtanH0 q11EdgeS005G022082F03AtanH1_exact hBridge33
theorem q11EdgeS005G022082F03AtanP0_exact : (q11EdgeS005G022082F03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082F03AtanP0 := by
  have hBridge1 : q11EdgeS005G022082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082F03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_635df41e035e3ee9 : q11EdgeS005G022082F03AtanP1 = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanP1_exact : (q11EdgeS005G022082F03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082F03AtanP1 := by
  have hBridge1 : q11EdgeS005G022082F03AtanP1 = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_635df41e035e3ee9
  have hBridge2 : q11EdgeS005G022082F03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082F03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge10 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (496745201829237413809 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1 * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F03AtanP0 * (q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (496745201829237413809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) = (496745201829237413809 : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F03AtanP0 * (q11EdgeS005G022082F03AtanDown ^ 2)) = q11EdgeS005G022082F03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03AtanDown ^ 2) 0 q11EdgeS005G022082F03AtanP0 q11EdgeS005G022082F03AtanP1 q11EdgeS005G022082F03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_3a7860a3114cd40a : q11EdgeS005G022082F03AtanP2 = N3.frac (246755795540369813286178449678638703888481) (((1 * 2 ^ 160 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanP2_exact : (q11EdgeS005G022082F03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082F03AtanP2 := by
  have hBridge1 : q11EdgeS005G022082F03AtanP2 = N3.frac (246755795540369813286178449678638703888481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a7860a3114cd40a
  have hBridge2 : q11EdgeS005G022082F03AtanP1 = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := root158SharedFracBridge_635df41e035e3ee9
  have hBridge3 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge10 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (496745201829237413809 : Int) * (496745201829237413809 : Int) * (((1 * 2 ^ 160 : Nat) : Int) : Int) = (246755795540369813286178449678638703888481 : Int) * ((1 * 2 ^ 80 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F03AtanP1 * (q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (246755795540369813286178449678638703888481) (((1 * 2 ^ 160 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (246755795540369813286178449678638703888481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) = (246755795540369813286178449678638703888481 : Int) * ((1 * 2 ^ 160 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F03AtanP1 * (q11EdgeS005G022082F03AtanDown ^ 2)) = q11EdgeS005G022082F03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03AtanDown ^ 2) 1 q11EdgeS005G022082F03AtanP1 q11EdgeS005G022082F03AtanP2 q11EdgeS005G022082F03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_903a737ff78fd1d9 : q11EdgeS005G022082F03AtanP3 = N3.frac (122574757458235044251453824132366593585846381893856736385434129) (((1 * 2 ^ 240 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanP3_exact : (q11EdgeS005G022082F03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082F03AtanP3 := by
  have hBridge1 : q11EdgeS005G022082F03AtanP3 = N3.frac (122574757458235044251453824132366593585846381893856736385434129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_903a737ff78fd1d9
  have hBridge2 : q11EdgeS005G022082F03AtanP2 = N3.frac (246755795540369813286178449678638703888481) (((1 * 2 ^ 160 : Nat) : Int)) := root158SharedFracBridge_3a7860a3114cd40a
  have hBridge3 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge10 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 160 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 160 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (246755795540369813286178449678638703888481 : Int) * (496745201829237413809 : Int) * (((1 * 2 ^ 240 : Nat) : Int) : Int) = (122574757458235044251453824132366593585846381893856736385434129 : Int) * ((1 * 2 ^ 160 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F03AtanP2 * (q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (122574757458235044251453824132366593585846381893856736385434129) (((1 * 2 ^ 240 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (122574757458235044251453824132366593585846381893856736385434129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) = (122574757458235044251453824132366593585846381893856736385434129 : Int) * ((1 * 2 ^ 240 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F03AtanP2 * (q11EdgeS005G022082F03AtanDown ^ 2)) = q11EdgeS005G022082F03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03AtanDown ^ 2) 2 q11EdgeS005G022082F03AtanP2 q11EdgeS005G022082F03AtanP3 q11EdgeS005G022082F03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_d2893e28fd428b16 : q11EdgeS005G022082F03AtanP4 = N3.frac (60888422632760791034864586835579335548393359084820846529008013507375396749684487361) (((1 * 2 ^ 320 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanP4_exact : (q11EdgeS005G022082F03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082F03AtanP4 := by
  have hBridge1 : q11EdgeS005G022082F03AtanP4 = N3.frac (60888422632760791034864586835579335548393359084820846529008013507375396749684487361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2893e28fd428b16
  have hBridge2 : q11EdgeS005G022082F03AtanP3 = N3.frac (122574757458235044251453824132366593585846381893856736385434129) (((1 * 2 ^ 240 : Nat) : Int)) := root158SharedFracBridge_903a737ff78fd1d9
  have hBridge3 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge10 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 240 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 240 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (122574757458235044251453824132366593585846381893856736385434129 : Int) * (496745201829237413809 : Int) * (((1 * 2 ^ 320 : Nat) : Int) : Int) = (60888422632760791034864586835579335548393359084820846529008013507375396749684487361 : Int) * ((1 * 2 ^ 240 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F03AtanP3 * (q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (60888422632760791034864586835579335548393359084820846529008013507375396749684487361) (((1 * 2 ^ 320 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (60888422632760791034864586835579335548393359084820846529008013507375396749684487361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) = (60888422632760791034864586835579335548393359084820846529008013507375396749684487361 : Int) * ((1 * 2 ^ 320 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F03AtanP3 * (q11EdgeS005G022082F03AtanDown ^ 2)) = q11EdgeS005G022082F03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03AtanDown ^ 2) 3 q11EdgeS005G022082F03AtanP3 q11EdgeS005G022082F03AtanP4 q11EdgeS005G022082F03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cb2a0c77e23c5ea6 : q11EdgeS005G022082F03AtanP5 = N3.frac (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049) (((1 * 2 ^ 400 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanP5_exact : (q11EdgeS005G022082F03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082F03AtanP5 := by
  have hBridge1 : q11EdgeS005G022082F03AtanP5 = N3.frac (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb2a0c77e23c5ea6
  have hBridge2 : q11EdgeS005G022082F03AtanP4 = N3.frac (60888422632760791034864586835579335548393359084820846529008013507375396749684487361) (((1 * 2 ^ 320 : Nat) : Int)) := root158SharedFracBridge_d2893e28fd428b16
  have hBridge3 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge10 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 320 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 320 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (60888422632760791034864586835579335548393359084820846529008013507375396749684487361 : Int) * (496745201829237413809 : Int) * (((1 * 2 ^ 400 : Nat) : Int) : Int) = (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049 : Int) * ((1 * 2 ^ 320 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F03AtanP4 * (q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049) (((1 * 2 ^ 400 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) = (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049 : Int) * ((1 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F03AtanP4 * (q11EdgeS005G022082F03AtanDown ^ 2)) = q11EdgeS005G022082F03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03AtanDown ^ 2) 4 q11EdgeS005G022082F03AtanP4 q11EdgeS005G022082F03AtanP5 q11EdgeS005G022082F03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_fffd553fe49722f6 : q11EdgeS005G022082F03AtanP6 = N3.frac (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641) (((1 * 2 ^ 480 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanP6_exact : (q11EdgeS005G022082F03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082F03AtanP6 := by
  have hBridge1 : q11EdgeS005G022082F03AtanP6 = N3.frac (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fffd553fe49722f6
  have hBridge2 : q11EdgeS005G022082F03AtanP5 = N3.frac (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049) (((1 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_cb2a0c77e23c5ea6
  have hBridge3 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-22287781447 : Int) * (-22287781447 : Int) * (((1 * 2 ^ 80 : Nat) : Int) : Int) = (496745201829237413809 : Int) * 1099511627776 * 1099511627776 := rfl
  have hBridge8 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082F03AtanDown ^ 2) = (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanDown) := pow_two q11EdgeS005G022082F03AtanDown
  have hBridge10 : (q11EdgeS005G022082F03AtanDown ^ 2) = N3.frac (496745201829237413809) (((1 * 2 ^ 80 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 80 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 80 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (30246031789774666442432748510909993728488219702046835310569351844136605859969280708745573396961587368049 : Int) * (496745201829237413809 : Int) * (((1 * 2 ^ 480 : Nat) : Int) : Int) = (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641 : Int) * ((1 * 2 ^ 400 : Nat) : Int) * ((1 * 2 ^ 80 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082F03AtanP5 * (q11EdgeS005G022082F03AtanDown ^ 2)) = N3.frac (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641) (((1 * 2 ^ 480 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) = (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641 : Int) * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082F03AtanP5 * (q11EdgeS005G022082F03AtanDown ^ 2)) = q11EdgeS005G022082F03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082F03AtanDown ^ 2) 5 q11EdgeS005G022082F03AtanP5 q11EdgeS005G022082F03AtanP6 q11EdgeS005G022082F03AtanP5_exact hBridge19
def q11EdgeS005G022082F03AtanSeries : QI := ⟨((-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383 : Rat) / (45045 * 2 ^ 520)), ((-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353 : Rat) / (45045 * 2 ^ 520))⟩
def q11EdgeS005G022082F03AtanShifted : QI := ⟨((3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649 : Rat) / (4295825958251953125 * 2 ^ 520)), ((3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G022082F03AtanPositive : QI := ⟨((19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377 : Rat) / (4295825958251953125 * 2 ^ 520)), ((19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471 : Rat) / (4295825958251953125 * 2 ^ 520))⟩
def q11EdgeS005G022082F03AtanValue : QI := ⟨((1480036667043 : Rat) / 1099511627776), ((1480036667045 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_47175c3cbfaddb9d : q11EdgeS005G022082F03AtanSeries.lo = N3.frac (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_a66604c50efeb8c8 : q11EdgeS005G022082F03AtanSeries.hi = N3.frac (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353) (((45045 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanSeries_exact : atser q11EdgeS005G022082F03AtanRatio = q11EdgeS005G022082F03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082F03AtanRatio q11EdgeS005G022082F03AtanDown q11EdgeS005G022082F03AtanUp q11EdgeS005G022082F03AtanH0 q11EdgeS005G022082F03AtanP6 q11EdgeS005G022082F03AtanSeries
    q11EdgeS005G022082F03AtanDown_exact q11EdgeS005G022082F03AtanUp_exact q11EdgeS005G022082F03AtanH0_exact q11EdgeS005G022082F03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F03AtanDown = N3.frac (-22287781447) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082F03AtanUp = N3.frac (-11143890723) (549755813888) := by simp only [q11EdgeS005G022082F03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082F03AtanH0 = N3.frac (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173) (((3465 * 2 ^ 400 : Nat) : Int)) := root158SharedFracBridge_8c376a7fd92b16bb
  have hBridge7 : q11EdgeS005G022082F03AtanP6 = N3.frac (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641) (((1 * 2 ^ 480 : Nat) : Int)) := root158SharedFracBridge_fffd553fe49722f6
  have hInt8 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-22287781447 : Int) * 1 < (0 : Int) * 1099511627776 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082F03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 400 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 400 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-22287781447 : Int) * (8946270626901950622862028171143606369509812451867570008555713530962422180923831785433966240882676084045016376333739327997173 : Int) * (((3465 * 2 ^ 440 : Nat) : Int) : Int) = (-199392524498106354180334405513605810815031824449183607337661663301231133138175455387544037627169240929689128705262285274669640057849331 : Int) * 1099511627776 * ((3465 * 2 ^ 400 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanH0) = N3.frac (-199392524498106354180334405513605810815031824449183607337661663301231133138175455387544037627169240929689128705262285274669640057849331) (((3465 * 2 ^ 440 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G022082F03AtanDown) = N3.frac (22287781447) (1099511627776) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-22287781447) (1099511627776))
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 480 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 480 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (22287781447 : Int) * (15024571165945147605991754559622986481161319142609395950810588362984829595937442103319323050040070358693779130445355797988641 : Int) * (((1 * 2 ^ 520 : Nat) : Int) : Int) = (334864358481483419032499493308942853409559063800695642240353155927687386610791028682997065391282532747069845657855793801725112796543527 : Int) * 1099511627776 * ((1 * 2 ^ 480 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G022082F03AtanDown) * q11EdgeS005G022082F03AtanP6) = N3.frac (334864358481483419032499493308942853409559063800695642240353155927687386610791028682997065391282532747069845657855793801725112796543527) (((1 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (334864358481483419032499493308942853409559063800695642240353155927687386610791028682997065391282532747069845657855793801725112796543527 : Int) * 1 * (((13 * 2 ^ 520 : Nat) : Int) : Int) = (334864358481483419032499493308942853409559063800695642240353155927687386610791028682997065391282532747069845657855793801725112796543527 : Int) * ((1 * 2 ^ 520 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G022082F03AtanDown) * q11EdgeS005G022082F03AtanP6) / (13 : Rat)) = N3.frac (334864358481483419032499493308942853409559063800695642240353155927687386610791028682997065391282532747069845657855793801725112796543527) (((13 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-199392524498106354180334405513605810815031824449183607337661663301231133138175455387544037627169240929689128705262285274669640057849331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) - (334864358481483419032499493308942853409559063800695642240353155927687386610791028682997065391282532747069845657855793801725112796543527 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanH0) - (((-q11EdgeS005G022082F03AtanDown) * q11EdgeS005G022082F03AtanP6) / (13 : Rat))) = N3.frac (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 440 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 440 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-199392524498106354180334405513605810815031824449183607337661663301231133138175455387544037627169240929689128705262285274669640057849331 : Int) * ((13 * 2 ^ 520 : Nat) : Int) + (334864358481483419032499493308942853409559063800695642240353155927687386610791028682997065391282532747069845657855793801725112796543527 : Int) * ((3465 * 2 ^ 440 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3133660024350742262367259827812050687393816053079152089319075653700072910905976384459553919266049712787700417269626170648992226338382984076437784948327217866273 : Int) * ((3465 * 2 ^ 440 : Nat) : Int) * ((13 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanH0) + (((-q11EdgeS005G022082F03AtanDown) * q11EdgeS005G022082F03AtanP6) / (13 : Rat))) = N3.frac (-3133660024350742262367259827812050687393816053079152089319075653700072910905976384459553919266049712787700417269626170648992226338382984076437784948327217866273) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-11143890723 : Int) * 1099511627776 - (-22287781447 : Int) * 549755813888) * (1099511627776 : Int) = (1 : Int) * 549755813888 * 1099511627776 := by decide +kernel
  have hBridge44 : (q11EdgeS005G022082F03AtanUp - q11EdgeS005G022082F03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-3133660024350742262367259827812050687393816053079152089319075653700072910905976384459553919266049712787700417269626170648992226338382984076437784948327217866273 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 520 : Nat) : Int)) * (((45045 * 2 ^ 520 : Nat) : Int) : Int) = (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanH0) + (((-q11EdgeS005G022082F03AtanDown) * q11EdgeS005G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F03AtanUp - q11EdgeS005G022082F03AtanDown)) = N3.frac (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353) (((45045 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G022082F03AtanSeries.lo = N3.frac (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47175c3cbfaddb9d
  have hBridge53 : q11EdgeS005G022082F03AtanSeries.hi = N3.frac (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a66604c50efeb8c8
  have hInt54 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanH0) - (((-q11EdgeS005G022082F03AtanDown) * q11EdgeS005G022082F03AtanP6) / (13 : Rat))) = q11EdgeS005G022082F03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) = (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G022082F03AtanDown * q11EdgeS005G022082F03AtanH0) + (((-q11EdgeS005G022082F03AtanDown) * q11EdgeS005G022082F03AtanP6) / (13 : Rat))) + (q11EdgeS005G022082F03AtanUp - q11EdgeS005G022082F03AtanDown)) = q11EdgeS005G022082F03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_3b103e33316d73d9 : q11EdgeS005G022082F03AtanShifted.lo = N3.frac (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_22917e69cae964c0 : q11EdgeS005G022082F03AtanShifted.hi = N3.frac (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanShifted_exact : atanS q11EdgeS005G022082F03AtanReduced = q11EdgeS005G022082F03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082F03AtanReduced q11EdgeS005G022082F03AtanRatio q11EdgeS005G022082F03AtanIndex q11EdgeS005G022082F03AtanSeries q11EdgeS005G022082F03AtanShifted
    q11EdgeS005G022082F03AtanIndex_exact q11EdgeS005G022082F03AtanRatio_exact q11EdgeS005G022082F03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082F03AtanSeries.lo = N3.frac (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_47175c3cbfaddb9d
  have hBridge9 : q11EdgeS005G022082F03AtanSeries.hi = N3.frac (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353) (((45045 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_a66604c50efeb8c8
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3133660024350742262369580437816327367487711274567783063293203898012211731706702031830132792855262494616473586932787758600929420368791924727483739980007264508383 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G022082F03AtanSeries.lo) = N3.frac (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 520 : Nat) : Int) + (-3133660024210123098918275957749466640177782876836706485982732028209622185659651514484417576907730524375205421428731766536628465010057530011964244136705376888353 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G022082F03AtanSeries.hi) = N3.frac (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082F03AtanShifted.lo = N3.frac (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b103e33316d73d9
  have hBridge21 : q11EdgeS005G022082F03AtanShifted.hi = N3.frac (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22917e69cae964c0
  have hInt22 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G022082F03AtanSeries.lo) = q11EdgeS005G022082F03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G022082F03AtanSeries.hi) = q11EdgeS005G022082F03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082F03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_e3a551d002dfb505 : q11EdgeS005G022082F03AtanPositive.lo = N3.frac (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_d4a4bdf11148a896 : q11EdgeS005G022082F03AtanPositive.hi = N3.frac (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := by simp only [q11EdgeS005G022082F03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082F03AtanPositive_exact : atanP q11EdgeS005G022082F03AtanMagnitude = q11EdgeS005G022082F03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082F03AtanMagnitude q11EdgeS005G022082F03AtanReduced q11EdgeS005G022082F03AtanShifted q11EdgeS005G022082F03AtanPositive
    q11EdgeS005G022082F03AtanReduced_exact q11EdgeS005G022082F03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F03AtanMagnitude = N3.frac (21294223568304639461) (4867243287500000000) := by simp only [q11EdgeS005G022082F03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4867243287500000000 : Int) := by decide +kernel
  have hInt7 : (1 : Int) * 4867243287500000000 < (21294223568304639461 : Int) * 1 := by decide +kernel
  have hBridge8 : (1 : Rat) < q11EdgeS005G022082F03AtanMagnitude := by simpa only [hBridge2, hBridge4] using N3.lt hInt5 hInt6 hInt7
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
  have hBridge23 : q11EdgeS005G022082F03AtanShifted.lo = N3.frac (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_3b103e33316d73d9
  have hBridge24 : q11EdgeS005G022082F03AtanShifted.hi = N3.frac (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_22917e69cae964c0
  have hInt25 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1 : Int) * (314159265358979323846 : Int) * (100000000000000000000 : Int) = (157079632679489661923 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (2 : Rat)) * PI.lo) = N3.frac (157079632679489661923) (100000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge21).trans (N3.mul hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt32 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt33 : ((157079632679489661923 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3313358338268681778060010358214056738082090453806248085635420326952354388635478344016345672137100352303541512160600878794821479532156532056660576716255173377214826470233316783 : Int) * 100000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377 : Int) * 100000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge34 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F03AtanShifted.hi) = N3.frac (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge29 hBridge24).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (100000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (1 : Int) * (314159265358979323847 : Int) * (200000000000000000000 : Int) = (314159265358979323847 : Int) * 2 * 100000000000000000000 := by decide +kernel
  have hBridge39 : (((1 : Rat) / (2 : Rat)) * PI.hi) = N3.frac (314159265358979323847) (200000000000000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge14 hBridge22).trans (N3.mul hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (200000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt42 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt43 : ((314159265358979323847 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) - (3313358338255271289572716228778761247633969562309046363034257074799191934200776031178294066088165474229932268336819749673684502555250361214890246688412735266809152765668909649 : Int) * 200000000000000000000) * (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) = (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471 : Int) * 200000000000000000000 * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge44 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F03AtanShifted.lo) = N3.frac (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge39 hBridge23).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hBridge45 : q11EdgeS005G022082F03AtanPositive.lo = N3.frac (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3a551d002dfb505
  have hBridge46 : q11EdgeS005G022082F03AtanPositive.hi = N3.frac (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4a4bdf11148a896
  have hInt47 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt48 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt49 : (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge50 : ((((1 : Rat) / (2 : Rat)) * PI.lo) - q11EdgeS005G022082F03AtanShifted.hi) = q11EdgeS005G022082F03AtanPositive.lo := by simpa only [hBridge34, hBridge45] using N3.eq hInt47 hInt48 hInt49
  have hInt51 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt52 : (((4295825958251953125 * 2 ^ 520 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt53 : (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) = (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := rfl
  have hBridge54 : ((((1 : Rat) / (2 : Rat)) * PI.hi) - q11EdgeS005G022082F03AtanShifted.lo) = q11EdgeS005G022082F03AtanPositive.hi := by simpa only [hBridge44, hBridge46] using N3.eq hInt51 hInt52 hInt53
  simp only [q11QIFields082, q11AtanPFinish082, if_pos hBridge8, smul, if_pos hBridge18, sub]
  exact ⟨hBridge50, hBridge54⟩
theorem q11EdgeS005G022082F03AtanValue_exact : atanI q11EdgeS005G022082F03AtanArgument = q11EdgeS005G022082F03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082F03AtanArgument q11EdgeS005G022082F03AtanMagnitude q11EdgeS005G022082F03AtanPositive q11EdgeS005G022082F03AtanValue
    q11EdgeS005G022082F03AtanMagnitude_exact q11EdgeS005G022082F03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F03AtanArgument = N3.frac (21294223568304639461) (4867243287500000000) := by simp only [q11EdgeS005G022082F03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (4867243287500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 4867243287500000000 ≤ (21294223568304639461 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G022082F03AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082F03AtanPositive.lo = N3.frac (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_e3a551d002dfb505
  have hBridge10 : q11EdgeS005G022082F03AtanPositive.hi = N3.frac (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471) (((4295825958251953125 * 2 ^ 520 : Nat) : Int)) := root158SharedFracBridge_d4a4bdf11148a896
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (1480036667043 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) ≤ (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 13504823671237141478744290412567709033187132431057000311705751119125741756310098595378312436100834614280622715329929188938115906421821159743426157038984822472957197164899991552 rfl
  have hInt13 : (19848014640191815151912958269651341718847342360125678472252361999720262765549223308592260275562786999183135313837252215615407735927575563350443195262359770766270093261912695377 : Int) * 1099511627776 < ((1480036667043 : Int)+1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 1240164322031029574730122576792211347972731665343985032521734848463292929594757937093377694781200661605546353322665150922903225689119593265292195487359369527042802835100008447 rfl
  have hBridge14 : (rdn q11EdgeS005G022082F03AtanPositive.lo) = N3.frac (1480036667043) 1099511627776 := root129_rdn_cert (1480036667043 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 520) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 520 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((1480036667045 : Int)-1) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) < (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 13504823784966475324439770218853732574033833234006433851079786188413090868283435230600966454361465244660422889937163660613815725294890646976374624333875955613317128443444330495 rfl
  have hInt17 : (19848014640205225640473977339052978064562835316569679796759324572355430146705063051268257055041246159919103008315443521115975558247744705891518620950756912641719358729108823471 : Int) * 1099511627776 ≤ (1480036667045 : Int) * ((4295825958251953125 * 2 ^ 520 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 1240164208301695729034642770506187807126030862394551493147699779175943817621421301870723676520570031225746178715430679247203406816050106032343728192468236386682871556555669504 rfl
  have hBridge18 : (rup q11EdgeS005G022082F03AtanPositive.hi) = N3.frac (1480036667045) 1099511627776 := root129_rup_cert (1480036667045 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G022082F03AtanValue.lo = N3.frac (1480036667043) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G022082F03AtanValue.hi = N3.frac (1480036667045) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1480036667043 : Int) * 1099511627776 = (1480036667043 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G022082F03AtanPositive.lo) = q11EdgeS005G022082F03AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1480036667045 : Int) * 1099511627776 = (1480036667045 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G022082F03AtanPositive.hi) = q11EdgeS005G022082F03AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G022082F03 : EV := ⟨⟨((1389513573929 : Rat) / 549755813888), ((347378393483 : Rat) / 137438953472)⟩, ⟨((1493861858965 : Rat) / 1099511627776), ((746930929483 : Rat) / 549755813888)⟩, ⟨((1480036667043 : Rat) / 1099511627776), ((1480036667045 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082F03AtU_exact : edge q11EdgeS005G022082F03U q11EdgeS005G022082Y = q11EdgeS005G022082F03 := by
  refine q11Edge082_exact q11EdgeS005G022082F03U q11EdgeS005G022082Y q11EdgeS005G022082F03LogArgument q11EdgeS005G022082F03AtanArgument q11EdgeS005G022082F03LogValue q11EdgeS005G022082F03AtanValue q11EdgeS005G022082F03
    q11EdgeS005G022082F03LogArgument_exact q11EdgeS005G022082F03AtanArgument_exact q11EdgeS005G022082F03LogValue_exact q11EdgeS005G022082F03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082F03U = N3.frac (6835445765425789266981) (1802050350894318845000) := by simp only [q11EdgeS005G022082F03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (1 : Int) := by decide +kernel
  have hInt17 : 0 < (1802050350894318845000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 1802050350894318845000 ≤ (6835445765425789266981 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G022082F03U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082F03LogValue.lo = N3.frac (1493861858965) (549755813888) := by simp only [q11EdgeS005G022082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082F03LogValue.hi = N3.frac (746930929483) (274877906944) := by simp only [q11EdgeS005G022082F03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (1493861858965 : Int) * (1099511627776 : Int) = (1493861858965 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.lo) = N3.frac (1493861858965) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (746930929483 : Int) * (549755813888 : Int) = (746930929483 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.hi) = N3.frac (746930929483) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082F03AtanValue.lo = N3.frac (1480036667043) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082F03AtanValue.hi = N3.frac (1480036667045) (1099511627776) := by simp only [q11EdgeS005G022082F03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((1493861858965 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (394350231189 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.lo) - (1 : Rat)) = N3.frac (394350231189) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (6835445765425789266981 : Int) * (394350231189 : Int) * (1981375314646124490616702238720000 : Int) = (2695559617875531060456752194070409 : Int) * 1802050350894318845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.lo) - (1 : Rat))) = N3.frac (2695559617875531060456752194070409) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (1480036667043 : Int) * (12383595716538278066354388992 : Int) = (14452420181668571661624140625 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.lo) = N3.frac (14452420181668571661624140625) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((2695559617875531060456752194070409 : Int) * 12383595716538278066354388992 + (14452420181668571661624140625 : Int) * 1981375314646124490616702238720000) * (1981375314646124490616702238720000 : Int) = (5007946846942502526316614694070409 : Int) * 1981375314646124490616702238720000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.lo)) = N3.frac (5007946846942502526316614694070409) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((746930929483 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (197175115595 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.hi) - (1 : Rat)) = N3.frac (197175115595) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (198137531464612449061670223872000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (6835445765425789266981 : Int) * (197175115595 : Int) * (198137531464612449061670223872000 : Int) = (269555961788236650622217798333739 : Int) * 1802050350894318845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.hi) - (1 : Rat))) = N3.frac (269555961788236650622217798333739) (198137531464612449061670223872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (1480036667045 : Int) * (12383595716538278066354388992 : Int) = (14452420181688101475315234375 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.hi) = N3.frac (14452420181688101475315234375) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (198137531464612449061670223872000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (198137531464612449061670223872000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((269555961788236650622217798333739 : Int) * 12383595716538278066354388992 + (14452420181688101475315234375 : Int) * 198137531464612449061670223872000) * (198137531464612449061670223872000 : Int) = (500794684695246274227261548333739 : Int) * 198137531464612449061670223872000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.hi)) = N3.frac (500794684695246274227261548333739) (198137531464612449061670223872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1981375314646124490616702238720000 : Nat) := by decide +kernel
  have hInt79 : (2779027147858 : Int) * 1981375314646124490616702238720000 ≤ (5007946846942502526316614694070409 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (5007946846942502526316614694070409 : Int) * 1099511627776 < ((2779027147858 : Int)+1) * 1981375314646124490616702238720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.lo))) = N3.frac (2779027147858) 1099511627776 := root129_rdn_cert (2779027147858 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (198137531464612449061670223872000 : Nat) := by decide +kernel
  have hInt83 : ((2779027147864 : Int)-1) * 198137531464612449061670223872000 < (500794684695246274227261548333739 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (500794684695246274227261548333739 : Int) * 1099511627776 ≤ (2779027147864 : Int) * 198137531464612449061670223872000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.hi))) = N3.frac (2779027147864) 1099511627776 := root129_rup_cert (2779027147864 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082F03.g.lo = N3.frac (1389513573929) (549755813888) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (2779027147858 : Int) * 549755813888 = (1389513573929 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.lo))) = q11EdgeS005G022082F03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082F03.g.hi = N3.frac (347378393483) (137438953472) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (2779027147864 : Int) * 137438953472 = (347378393483 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082F03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082F03AtanValue.hi))) = q11EdgeS005G022082F03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082F03.l.lo = N3.frac (1493861858965) (1099511627776) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1493861858965 : Int) * 1099511627776 = (1493861858965 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.lo) = q11EdgeS005G022082F03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082F03.l.hi = N3.frac (746930929483) (549755813888) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (746930929483 : Int) * 549755813888 = (746930929483 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082F03LogValue.hi) = q11EdgeS005G022082F03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082F03.a.lo = N3.frac (1480036667043) (1099511627776) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1480036667043 : Int) * 1099511627776 = (1480036667043 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082F03AtanValue.lo = q11EdgeS005G022082F03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082F03.a.hi = N3.frac (1480036667045) (1099511627776) := by simp only [q11EdgeS005G022082F03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (1480036667045 : Int) * 1099511627776 = (1480036667045 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082F03AtanValue.hi = q11EdgeS005G022082F03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082F03_exact : edge (q11EdgeS005G022082X + frequencyEdge 3) q11EdgeS005G022082Y = q11EdgeS005G022082F03 := by
  rw [q11EdgeS005G022082F03U_exact]
  exact q11EdgeS005G022082F03AtU_exact

end Li2Lean.P0.Q11Data
end
