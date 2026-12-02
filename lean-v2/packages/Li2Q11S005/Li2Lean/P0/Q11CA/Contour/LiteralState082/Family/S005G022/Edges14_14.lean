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

def q11EdgeS005G022082E0U : Rat := ((528269537295673309481 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082E0LogArgument : Rat := ((2720115890011115228400650116533447204489361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082E0AtanArgument : Rat := ((528269537295673309481 : Rat) / 1562385095287500000000)
theorem q11EdgeS005G022082E0U_exact : q11EdgeS005G022082X = q11EdgeS005G022082E0U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E0U = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (528269537295673309481 : Int) * 1802050350894318845000 = (528269537295673309481 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082X = q11EdgeS005G022082E0U := by simpa only [hBridge1, hBridge2] using N3.eq hInt3 hInt4 hInt5
  exact hBridge6
theorem q11EdgeS005G022082E0LogArgument_exact : q11EdgeS005G022082E0U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082E0LogArgument := by
  have hBridge1 : q11EdgeS005G022082E0U = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (528269537295673309481 : Int) * (528269537295673309481 : Int) * (3247385467158337676087497696522134025000000 : Int) = (279068704034584773692993866533447204489361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0U * q11EdgeS005G022082E0U) = N3.frac (279068704034584773692993866533447204489361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0U ^ 2) = (q11EdgeS005G022082E0U * q11EdgeS005G022082E0U) := pow_two q11EdgeS005G022082E0U
  have hBridge8 : (q11EdgeS005G022082E0U ^ 2) = N3.frac (279068704034584773692993866533447204489361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((279068704034584773692993866533447204489361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (2720115890011115228400650116533447204489361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082E0U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082E0LogArgument = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2720115890011115228400650116533447204489361 : Int) * 3247385467158337676087497696522134025000000 = (2720115890011115228400650116533447204489361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082E0U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082E0LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082E0AtanArgument_exact : q11EdgeS005G022082E0U / q11EdgeS005G022082Y = q11EdgeS005G022082E0AtanArgument := by
  have hBridge1 : q11EdgeS005G022082E0U = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (528269537295673309481 : Int) * 360410070178863769 * (1562385095287500000000 : Int) = (528269537295673309481 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E0U / q11EdgeS005G022082Y) = N3.frac (528269537295673309481) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082E0AtanArgument = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (528269537295673309481 : Int) * 1562385095287500000000 = (528269537295673309481 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082E0U / q11EdgeS005G022082Y) = q11EdgeS005G022082E0AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082E0LogK : Int := 0
def q11EdgeS005G022082E0LogDown : Rat := ((920986769267 : Rat) / 1099511627776)
def q11EdgeS005G022082E0LogUp : Rat := ((230246692317 : Rat) / 274877906944)
def q11EdgeS005G022082E0LogY : Rat := ((-178524858509 : Rat) / 2020498397043)
theorem q11EdgeS005G022082E0LogK_exact : logRed q11EdgeS005G022082E0LogArgument = q11EdgeS005G022082E0LogK := by
  have hBridge1 : q11EdgeS005G022082E0LogArgument = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (529183631026037802768260325371277664424241 : Int) * 2720115890011115228400650116533447204489361 + (-443261453881945157904020987422201666228259 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082E0LogArgument.num = (2720115890011115228400650116533447204489361 : Int) ∧ q11EdgeS005G022082E0LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (529183631026037802768260325371277664424241) (-443261453881945157904020987422201666228259) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2720115890011115228400650116533447204489361 := by decide +kernel
  have hInt6 : (2720115890011115228400650116533447204489361 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2720115890011115228400650116533447204489361 = 140 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 141 ≤ 3247385467158337676087497696522134025000000 := by decide +kernel
  have hInt9 : (3247385467158337676087497696522134025000000 : Nat) < 2 ^ (141 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 3247385467158337676087497696522134025000000 = 141 := N3.log2 hInt8 hInt9
  have hInt11 : (-1 : Int) < 0 := by decide +kernel
  have hInt12 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge13 : ((2 : Rat) ^ 1) = 2 := by exact_mod_cast hInt12
  have hBridge14 : ((1 : Rat) / 2) = N3.frac (1) (2) := by simp only [N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge15 : pow2z (-1 : Int) = ((1 : Rat) / 2) := by rw [root129_pow2z_neg _ hInt11]; change 1 / (2 : Rat) ^ 1 = ((1 : Rat) / 2); rw [hBridge13]
  have hBridge16 : pow2z (-1 : Int) = ((1 : Rat) / 2) := hBridge15
  have hBridge17 : pow2z (-1 : Int) = N3.frac (1) (2) := hBridge16.trans hBridge14
  have hInt18 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1623692733579168838043748848261067012500000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (2720115890011115228400650116533447204489361 : Int) * 2 * (1623692733579168838043748848261067012500000 : Int) = (2720115890011115228400650116533447204489361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G022082E0LogArgument / pow2z (-1 : Int)) = N3.frac (2720115890011115228400650116533447204489361) (1623692733579168838043748848261067012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
  have hBridge24 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hBridge25 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (4 : Int) * 1 * (3 : Int) = (4 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge31 : ((4 : Rat) / (3 : Rat)) = N3.frac (4) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge24 hBridge25).trans (N3.div hInt26 hInt29 hInt27 hInt28 hInt30)
  have hBridge32 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge33 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt34 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt38 : (2 : Int) * 1 * (3 : Int) = (2 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge39 : ((2 : Rat) / (3 : Rat)) = N3.frac (2) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge33).trans (N3.div hInt34 hInt37 hInt35 hInt36 hInt38)
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : 0 < (1623692733579168838043748848261067012500000 : Int) := by decide +kernel
  have hInt42 : (4 : Int) * 1623692733579168838043748848261067012500000 < (2720115890011115228400650116533447204489361 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082E0LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (140 : Int) - 141 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082E0LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082E0LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2720115890011115228400650116533447204489361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G022082E0LogArgument (-1) he hBridge43
theorem q11EdgeS005G022082E0LogDown_exact : rdn (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK) = q11EdgeS005G022082E0LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G022082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogArgument = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2720115890011115228400650116533447204489361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (2720115890011115228400650116533447204489361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK) = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : (920986769267 : Int) * 3247385467158337676087497696522134025000000 ≤ (2720115890011115228400650116533447204489361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2720115890011115228400650116533447204489361 : Int) * 1099511627776 < ((920986769267 : Int)+1) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK)) = N3.frac (920986769267) 1099511627776 := root129_rdn_cert (920986769267 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082E0LogDown = N3.frac (920986769267) (1099511627776) := by simp only [q11EdgeS005G022082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (920986769267 : Int) * 1099511627776 = (920986769267 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK)) = q11EdgeS005G022082E0LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082E0LogUp_exact : rup (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK) = q11EdgeS005G022082E0LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082E0LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082E0LogK]
  have hBridge8 : pow2z q11EdgeS005G022082E0LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogArgument = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2720115890011115228400650116533447204489361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (2720115890011115228400650116533447204489361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK) = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : ((920986769268 : Int)-1) * 3247385467158337676087497696522134025000000 < (2720115890011115228400650116533447204489361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2720115890011115228400650116533447204489361 : Int) * 1099511627776 ≤ (920986769268 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK)) = N3.frac (920986769268) 1099511627776 := root129_rup_cert (920986769268 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082E0LogUp = N3.frac (230246692317) (274877906944) := by simp only [q11EdgeS005G022082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (920986769268 : Int) * 274877906944 = (230246692317 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082E0LogArgument / pow2z q11EdgeS005G022082E0LogK)) = q11EdgeS005G022082E0LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082E0LogY_exact : logCoordinate q11EdgeS005G022082E0LogDown = q11EdgeS005G022082E0LogY := by
  have hBridge1 : q11EdgeS005G022082E0LogDown = N3.frac (920986769267) (1099511627776) := by simp only [q11EdgeS005G022082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((920986769267 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-178524858509 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082E0LogDown - (1 : Rat)) = N3.frac (-178524858509) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((920986769267 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2020498397043 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082E0LogDown + (1 : Rat)) = N3.frac (2020498397043) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-178524858509 : Int) * 1099511627776 * (2020498397043 : Int) = (-178524858509 : Int) * 1099511627776 * (2020498397043 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082E0LogDown - (1 : Rat)) / (q11EdgeS005G022082E0LogDown + (1 : Rat))) = N3.frac (-178524858509) (2020498397043) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082E0LogDown = ((q11EdgeS005G022082E0LogDown - (1 : Rat)) / (q11EdgeS005G022082E0LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082E0LogDown = N3.frac (-178524858509) (2020498397043) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-178524858509 : Int) * 2020498397043 = (-178524858509 : Int) * 2020498397043 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082E0LogDown = q11EdgeS005G022082E0LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082E0LogH0 : Rat := ((20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828 : Rat) / 20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565)
def q11EdgeS005G022082E0LogH1 : Rat := ((1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423 : Rat) / 5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685)
def q11EdgeS005G022082E0LogH2 : Rat := ((250872046280727473879315307473402575579900982901938623921552156180885355488 : Rat) / 1247361961876170880669669202244087725573021726628014906149550894621279132565)
def q11EdgeS005G022082E0LogH3 : Rat := ((8783209885770867312175854796863714592581506405195 : Rat) / 61109041434894381247698110712824230516295651960937)
def q11EdgeS005G022082E0LogH4 : Rat := ((1673829319368058644811484 : Rat) / 14968850498995552394194113)
def q11EdgeS005G022082E0LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082E0LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082E0LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082E0LogP1 : Rat := ((31871125105658469703081 : Rat) / 4082413772453332471143849)
def q11EdgeS005G022082E0LogP2 : Rat := ((1015768615500533601594927092246885580300892561 : Rat) / 16666102209516649431190393830770244686262450534801)
def q11EdgeS005G022082E0LogP3 : Rat := ((32373688623019001469335783705193641066857919800002553012280951680441 : Rat) / 68037925193245684400163774667859330485801185088800813062702776070251589049)
def q11EdgeS005G022082E0LogP4 : Rat := ((1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721 : Rat) / 277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601)
def q11EdgeS005G022082E0LogP5 : Rat := ((32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401 : Rat) / 1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249)
def q11EdgeS005G022082E0LogP6 : Rat := ((1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481 : Rat) / 4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401)
theorem q11EdgeS005G022082E0LogH6_exact : hsum (q11EdgeS005G022082E0LogY ^ 2) 6 0 = q11EdgeS005G022082E0LogH6 := by
  have hBridge1 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge8 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082E0LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082E0LogH5_exact : hsum (q11EdgeS005G022082E0LogY ^ 2) 5 1 = q11EdgeS005G022082E0LogH5 := by
  have hBridge1 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge8 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E0LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E0LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31871125105658469703081 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4082413772453332471143849 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH6)) = q11EdgeS005G022082E0LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 5 0 q11EdgeS005G022082E0LogH6 q11EdgeS005G022082E0LogH5 q11EdgeS005G022082E0LogH6_exact hBridge32
theorem q11EdgeS005G022082E0LogH4_exact : hsum (q11EdgeS005G022082E0LogY ^ 2) 4 2 = q11EdgeS005G022082E0LogH4 := by
  have hBridge1 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge8 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogH4 = N3.frac (1673829319368058644811484) (14968850498995552394194113) := by simp only [q11EdgeS005G022082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E0LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E0LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44906551496986657182582339 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31871125105658469703081 : Int) * (1 : Int) * (44906551496986657182582339 : Int) = (31871125105658469703081 : Int) * 4082413772453332471143849 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH5) = N3.frac (31871125105658469703081) (44906551496986657182582339) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44906551496986657182582339 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (14968850498995552394194113 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44906551496986657182582339 + (31871125105658469703081 : Int) * 9) * (14968850498995552394194113 : Int) = (1673829319368058644811484 : Int) * 9 * 44906551496986657182582339 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH5)) = N3.frac (1673829319368058644811484) (14968850498995552394194113) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (14968850498995552394194113 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (14968850498995552394194113 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1673829319368058644811484 : Int) * 14968850498995552394194113 = (1673829319368058644811484 : Int) * 14968850498995552394194113 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH5)) = q11EdgeS005G022082E0LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 4 1 q11EdgeS005G022082E0LogH5 q11EdgeS005G022082E0LogH4 q11EdgeS005G022082E0LogH5_exact hBridge32
theorem q11EdgeS005G022082E0LogH3_exact : hsum (q11EdgeS005G022082E0LogY ^ 2) 3 3 = q11EdgeS005G022082E0LogH3 := by
  have hBridge1 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge8 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogH3 = N3.frac (8783209885770867312175854796863714592581506405195) (61109041434894381247698110712824230516295651960937) := by simp only [q11EdgeS005G022082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E0LogH4 = N3.frac (1673829319368058644811484) (14968850498995552394194113) := by simp only [q11EdgeS005G022082E0LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (14968850498995552394194113 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (61109041434894381247698110712824230516295651960937 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31871125105658469703081 : Int) * (1673829319368058644811484 : Int) * (61109041434894381247698110712824230516295651960937 : Int) = (53346823643098562504696123603110233110698982204 : Int) * 4082413772453332471143849 * 14968850498995552394194113 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH4) = N3.frac (53346823643098562504696123603110233110698982204) (61109041434894381247698110712824230516295651960937) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (61109041434894381247698110712824230516295651960937 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (61109041434894381247698110712824230516295651960937 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 61109041434894381247698110712824230516295651960937 + (53346823643098562504696123603110233110698982204 : Int) * 7) * (61109041434894381247698110712824230516295651960937 : Int) = (8783209885770867312175854796863714592581506405195 : Int) * 7 * 61109041434894381247698110712824230516295651960937 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH4)) = N3.frac (8783209885770867312175854796863714592581506405195) (61109041434894381247698110712824230516295651960937) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (61109041434894381247698110712824230516295651960937 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (61109041434894381247698110712824230516295651960937 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (8783209885770867312175854796863714592581506405195 : Int) * 61109041434894381247698110712824230516295651960937 = (8783209885770867312175854796863714592581506405195 : Int) * 61109041434894381247698110712824230516295651960937 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH4)) = q11EdgeS005G022082E0LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 3 2 q11EdgeS005G022082E0LogH4 q11EdgeS005G022082E0LogH3 q11EdgeS005G022082E0LogH4_exact hBridge32
theorem q11EdgeS005G022082E0LogH2_exact : hsum (q11EdgeS005G022082E0LogY ^ 2) 2 4 = q11EdgeS005G022082E0LogH2 := by
  have hBridge1 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge8 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogH2 = N3.frac (250872046280727473879315307473402575579900982901938623921552156180885355488) (1247361961876170880669669202244087725573021726628014906149550894621279132565) := by simp only [q11EdgeS005G022082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E0LogH3 = N3.frac (8783209885770867312175854796863714592581506405195) (61109041434894381247698110712824230516295651960937) := by simp only [q11EdgeS005G022082E0LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (61109041434894381247698110712824230516295651960937 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (249472392375234176133933840448817545114604345325602981229910178924255826513 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31871125105658469703081 : Int) * (8783209885770867312175854796863714592581506405195 : Int) * (249472392375234176133933840448817545114604345325602981229910178924255826513 : Int) = (279930781098659549076293404917006093059327515267128538328395451325905795 : Int) * 4082413772453332471143849 * 61109041434894381247698110712824230516295651960937 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH3) = N3.frac (279930781098659549076293404917006093059327515267128538328395451325905795) (249472392375234176133933840448817545114604345325602981229910178924255826513) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (249472392375234176133933840448817545114604345325602981229910178924255826513 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1247361961876170880669669202244087725573021726628014906149550894621279132565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 249472392375234176133933840448817545114604345325602981229910178924255826513 + (279930781098659549076293404917006093059327515267128538328395451325905795 : Int) * 5) * (1247361961876170880669669202244087725573021726628014906149550894621279132565 : Int) = (250872046280727473879315307473402575579900982901938623921552156180885355488 : Int) * 5 * 249472392375234176133933840448817545114604345325602981229910178924255826513 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH3)) = N3.frac (250872046280727473879315307473402575579900982901938623921552156180885355488) (1247361961876170880669669202244087725573021726628014906149550894621279132565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1247361961876170880669669202244087725573021726628014906149550894621279132565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1247361961876170880669669202244087725573021726628014906149550894621279132565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (250872046280727473879315307473402575579900982901938623921552156180885355488 : Int) * 1247361961876170880669669202244087725573021726628014906149550894621279132565 = (250872046280727473879315307473402575579900982901938623921552156180885355488 : Int) * 1247361961876170880669669202244087725573021726628014906149550894621279132565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH3)) = q11EdgeS005G022082E0LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 2 3 q11EdgeS005G022082E0LogH3 q11EdgeS005G022082E0LogH2 q11EdgeS005G022082E0LogH3_exact hBridge32
theorem q11EdgeS005G022082E0LogH1_exact : hsum (q11EdgeS005G022082E0LogY ^ 2) 1 5 = q11EdgeS005G022082E0LogH1 := by
  have hBridge1 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge8 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogH1 = N3.frac (1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423) (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685) := by simp only [q11EdgeS005G022082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E0LogH2 = N3.frac (250872046280727473879315307473402575579900982901938623921552156180885355488) (1247361961876170880669669202244087725573021726628014906149550894621279132565) := by simp only [q11EdgeS005G022082E0LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1247361961876170880669669202244087725573021726628014906149550894621279132565 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31871125105658469703081 : Int) * (250872046280727473879315307473402575579900982901938623921552156180885355488 : Int) * (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) = (7995574372525606912244071346324346880075831763827029891638154058856406346537529245195884493858528 : Int) * 4082413772453332471143849 * 1247361961876170880669669202244087725573021726628014906149550894621279132565 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH2) = N3.frac (7995574372525606912244071346324346880075831763827029891638154058856406346537529245195884493858528) (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 + (7995574372525606912244071346324346880075831763827029891638154058856406346537529245195884493858528 : Int) * 3) * (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) = (1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423 : Int) * 3 * 5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH2)) = N3.frac (1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423) (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423 : Int) * 5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 = (1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423 : Int) * 5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH2)) = q11EdgeS005G022082E0LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 1 4 q11EdgeS005G022082E0LogH2 q11EdgeS005G022082E0LogH1 q11EdgeS005G022082E0LogH2_exact hBridge32
theorem q11EdgeS005G022082E0LogH0_exact : hsum (q11EdgeS005G022082E0LogY ^ 2) 0 6 = q11EdgeS005G022082E0LogH0 := by
  have hBridge1 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge8 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082E0LogH0 = N3.frac (20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828) (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565) := by simp only [q11EdgeS005G022082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082E0LogH1 = N3.frac (1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423) (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685) := by simp only [q11EdgeS005G022082E0LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (31871125105658469703081 : Int) * (1705411458505088487732040820056880885438350087527101956355348874525574064304271365967464017845639423 : Int) * (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) = (54353381950639153248315911461644192145761854510529541287756075002667239319719769769481793039532972949290383891153398162263 : Int) * 4082413772453332471143849 * 5092247652397688642459390246131669615674822767289824779391132161400152973873201510166804400055342685 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH1) = N3.frac (54353381950639153248315911461644192145761854510529541287756075002667239319719769769481793039532972949290383891153398162263) (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 + (54353381950639153248315911461644192145761854510529541287756075002667239319719769769481793039532972949290383891153398162263 : Int) * 1) * (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) = (20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828 : Int) * 1 * 20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH1)) = N3.frac (20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828) (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828 : Int) * 20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 = (20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828 : Int) * 20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082E0LogY ^ 2) * q11EdgeS005G022082E0LogH1)) = q11EdgeS005G022082E0LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 0 5 q11EdgeS005G022082E0LogH1 q11EdgeS005G022082E0LogH0 q11EdgeS005G022082E0LogH1_exact hBridge32
theorem q11EdgeS005G022082E0LogP0_exact : (q11EdgeS005G022082E0LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082E0LogP0 := by
  have hBridge1 : q11EdgeS005G022082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082E0LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082E0LogP1_exact : (q11EdgeS005G022082E0LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082E0LogP1 := by
  have hBridge1 : q11EdgeS005G022082E0LogP1 = N3.frac (31871125105658469703081) (4082413772453332471143849) := by simp only [q11EdgeS005G022082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E0LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E0LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge10 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (31871125105658469703081 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 1 * 4082413772453332471143849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogP0 * (q11EdgeS005G022082E0LogY ^ 2)) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (31871125105658469703081 : Int) * 4082413772453332471143849 = (31871125105658469703081 : Int) * 4082413772453332471143849 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E0LogP0 * (q11EdgeS005G022082E0LogY ^ 2)) = q11EdgeS005G022082E0LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 0 q11EdgeS005G022082E0LogP0 q11EdgeS005G022082E0LogP1 q11EdgeS005G022082E0LogP0_exact hBridge19
theorem q11EdgeS005G022082E0LogP2_exact : (q11EdgeS005G022082E0LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082E0LogP2 := by
  have hBridge1 : q11EdgeS005G022082E0LogP2 = N3.frac (1015768615500533601594927092246885580300892561) (16666102209516649431190393830770244686262450534801) := by simp only [q11EdgeS005G022082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E0LogP1 = N3.frac (31871125105658469703081) (4082413772453332471143849) := by simp only [q11EdgeS005G022082E0LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge10 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge9.trans hBridge8
  have hInt11 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (16666102209516649431190393830770244686262450534801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (31871125105658469703081 : Int) * (31871125105658469703081 : Int) * (16666102209516649431190393830770244686262450534801 : Int) = (1015768615500533601594927092246885580300892561 : Int) * 4082413772453332471143849 * 4082413772453332471143849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogP1 * (q11EdgeS005G022082E0LogY ^ 2)) = N3.frac (1015768615500533601594927092246885580300892561) (16666102209516649431190393830770244686262450534801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (16666102209516649431190393830770244686262450534801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (16666102209516649431190393830770244686262450534801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1015768615500533601594927092246885580300892561 : Int) * 16666102209516649431190393830770244686262450534801 = (1015768615500533601594927092246885580300892561 : Int) * 16666102209516649431190393830770244686262450534801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E0LogP1 * (q11EdgeS005G022082E0LogY ^ 2)) = q11EdgeS005G022082E0LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 1 q11EdgeS005G022082E0LogP1 q11EdgeS005G022082E0LogP2 q11EdgeS005G022082E0LogP1_exact hBridge19
theorem q11EdgeS005G022082E0LogP3_exact : (q11EdgeS005G022082E0LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082E0LogP3 := by
  have hBridge1 : q11EdgeS005G022082E0LogP3 = N3.frac (32373688623019001469335783705193641066857919800002553012280951680441) (68037925193245684400163774667859330485801185088800813062702776070251589049) := by simp only [q11EdgeS005G022082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E0LogP2 = N3.frac (1015768615500533601594927092246885580300892561) (16666102209516649431190393830770244686262450534801) := by simp only [q11EdgeS005G022082E0LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge10 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge9.trans hBridge8
  have hInt11 : (16666102209516649431190393830770244686262450534801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (68037925193245684400163774667859330485801185088800813062702776070251589049 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1015768615500533601594927092246885580300892561 : Int) * (31871125105658469703081 : Int) * (68037925193245684400163774667859330485801185088800813062702776070251589049 : Int) = (32373688623019001469335783705193641066857919800002553012280951680441 : Int) * 16666102209516649431190393830770244686262450534801 * 4082413772453332471143849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogP2 * (q11EdgeS005G022082E0LogY ^ 2)) = N3.frac (32373688623019001469335783705193641066857919800002553012280951680441) (68037925193245684400163774667859330485801185088800813062702776070251589049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (68037925193245684400163774667859330485801185088800813062702776070251589049 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (68037925193245684400163774667859330485801185088800813062702776070251589049 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32373688623019001469335783705193641066857919800002553012280951680441 : Int) * 68037925193245684400163774667859330485801185088800813062702776070251589049 = (32373688623019001469335783705193641066857919800002553012280951680441 : Int) * 68037925193245684400163774667859330485801185088800813062702776070251589049 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E0LogP2 * (q11EdgeS005G022082E0LogY ^ 2)) = q11EdgeS005G022082E0LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 2 q11EdgeS005G022082E0LogP2 q11EdgeS005G022082E0LogP3 q11EdgeS005G022082E0LogP2_exact hBridge19
theorem q11EdgeS005G022082E0LogP4_exact : (q11EdgeS005G022082E0LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082E0LogP4 := by
  have hBridge1 : q11EdgeS005G022082E0LogP4 = N3.frac (1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721) (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601) := by simp only [q11EdgeS005G022082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E0LogP3 = N3.frac (32373688623019001469335783705193641066857919800002553012280951680441) (68037925193245684400163774667859330485801185088800813062702776070251589049) := by simp only [q11EdgeS005G022082E0LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge10 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge9.trans hBridge8
  have hInt11 : (68037925193245684400163774667859330485801185088800813062702776070251589049 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32373688623019001469335783705193641066857919800002553012280951680441 : Int) * (31871125105658469703081 : Int) * (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 : Int) = (1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721 : Int) * 68037925193245684400163774667859330485801185088800813062702776070251589049 * 4082413772453332471143849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogP3 * (q11EdgeS005G022082E0LogY ^ 2)) = N3.frac (1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721) (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721 : Int) * 277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 = (1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721 : Int) * 277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E0LogP3 * (q11EdgeS005G022082E0LogY ^ 2)) = q11EdgeS005G022082E0LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 3 q11EdgeS005G022082E0LogP3 q11EdgeS005G022082E0LogP4 q11EdgeS005G022082E0LogP3_exact hBridge19
theorem q11EdgeS005G022082E0LogP5_exact : (q11EdgeS005G022082E0LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082E0LogP5 := by
  have hBridge1 : q11EdgeS005G022082E0LogP5 = N3.frac (32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401) (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249) := by simp only [q11EdgeS005G022082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E0LogP4 = N3.frac (1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721) (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601) := by simp only [q11EdgeS005G022082E0LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge10 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge9.trans hBridge8
  have hInt11 : (277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1031785880235870871756615653360781608914941726076841168894121804400833692970877093265138721 : Int) * (31871125105658469703081 : Int) * (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 : Int) = (32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401 : Int) * 277758962858055744134148558879909251764081241852172260694061754258190162211265536918189330912109601 * 4082413772453332471143849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogP4 * (q11EdgeS005G022082E0LogY ^ 2)) = N3.frac (32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401) (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401 : Int) * 1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 = (32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401 : Int) * 1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E0LogP4 * (q11EdgeS005G022082E0LogY ^ 2)) = q11EdgeS005G022082E0LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 4 q11EdgeS005G022082E0LogP4 q11EdgeS005G022082E0LogP5 q11EdgeS005G022082E0LogP4_exact hBridge19
theorem q11EdgeS005G022082E0LogP6_exact : (q11EdgeS005G022082E0LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082E0LogP6 := by
  have hBridge1 : q11EdgeS005G022082E0LogP6 = N3.frac (1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481) (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401) := by simp only [q11EdgeS005G022082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082E0LogP5 = N3.frac (32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401) (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249) := by simp only [q11EdgeS005G022082E0LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge10 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge9.trans hBridge8
  have hInt11 : (1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (32884176871249387204582590718833819696477201741371952877993225766639419552644047881951383268553130943425146099401 : Int) * (31871125105658469703081 : Int) * (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 : Int) = (1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481 : Int) * 1133927015394080408011751274057540205927971946068458949544417174419403479619224608975200788351254387144192918306530124994249 * 4082413772453332471143849 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082E0LogP5 * (q11EdgeS005G022082E0LogY ^ 2)) = N3.frac (1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481) (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481 : Int) * 4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 = (1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481 : Int) * 4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082E0LogP5 * (q11EdgeS005G022082E0LogY ^ 2)) = q11EdgeS005G022082E0LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0LogY ^ 2) 5 q11EdgeS005G022082E0LogP5 q11EdgeS005G022082E0LogP6 q11EdgeS005G022082E0LogP5_exact hBridge19
def q11EdgeS005G022082E0LogPositive : QI := ⟨((-97403379355 : Rat) / 549755813888), ((-48701689677 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082E0LogPositive_exact : logPos q11EdgeS005G022082E0LogArgument q11EdgeS005G022082E0LogK = q11EdgeS005G022082E0LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082E0LogArgument q11EdgeS005G022082E0LogK q11EdgeS005G022082E0LogDown q11EdgeS005G022082E0LogUp q11EdgeS005G022082E0LogY q11EdgeS005G022082E0LogH0 q11EdgeS005G022082E0LogP6 q11EdgeS005G022082E0LogPositive
    q11EdgeS005G022082E0LogDown_exact q11EdgeS005G022082E0LogUp_exact q11EdgeS005G022082E0LogY_exact q11EdgeS005G022082E0LogH0_exact q11EdgeS005G022082E0LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E0LogDown = N3.frac (920986769267) (1099511627776) := by simp only [q11EdgeS005G022082E0LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082E0LogUp = N3.frac (230246692317) (274877906944) := by simp only [q11EdgeS005G022082E0LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082E0LogY = N3.frac (-178524858509) (2020498397043) := by simp only [q11EdgeS005G022082E0LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082E0LogH0 = N3.frac (20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828) (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565) := by simp only [q11EdgeS005G022082E0LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082E0LogP6 = N3.frac (1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481) (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401) := by simp only [q11EdgeS005G022082E0LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (920986769267 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082E0LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2020498397043 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-178524858509 : Int) * 1 < (0 : Int) * 2020498397043 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082E0LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082E0LogY) = N3.frac (178524858509) (2020498397043) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-178524858509) (2020498397043))
  have hInt18 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-178524858509 : Int) * (20843015330842113300130422602516547967491914199098943616268737606025064365672170934314829579479196737259493886177539023056828 : Int) * (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 : Int) = (-3720996362839506100724330746360642273227605513995706964385745171635672001789242152727417283536971567428225594446795704945046307366349452 : Int) * 2020498397043 * 20788661948891474146882106691054903775346152344588414074980981531022397126352451164545347786439663764310203502286385624894565 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0) = N3.frac (-3720996362839506100724330746360642273227605513995706964385745171635672001789242152727417283536971567428225594446795704945046307366349452) (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-3720996362839506100724330746360642273227605513995706964385745171635672001789242152727417283536971567428225594446795704945046307366349452 : Int) * (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 : Int) = (-7441992725679012201448661492721284546455211027991413928771490343271344003578484305454834567073943134856451188893591409890092614732698904 : Int) * 1 * 42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) = N3.frac (-7441992725679012201448661492721284546455211027991413928771490343271344003578484305454834567073943134856451188893591409890092614732698904) (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (9353208873784479057634367031320602309914678861487850531335378602852317018058100450261905722024640629794086349378098690971379670291968818046741570512843084346243 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (178524858509 : Int) * (1048055715060189931432312649663069246364610276089709797085013825716227798776590040767302519737171122917070919953702105923326621781954481 : Int) * (9353208873784479057634367031320602309914678861487850531335378602852317018058100450261905722024640629794086349378098690971379670291968818046741570512843084346243 : Int) = (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829 : Int) * 2020498397043 * 4629159264601695800927920316425126931842054019416597541849207865792135582589644895526512507060900475433768744996656701102308982502285811909576724401 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) = N3.frac (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829) (9353208873784479057634367031320602309914678861487850531335378602852317018058100450261905722024640629794086349378098690971379670291968818046741570512843084346243) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2020498397043 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-178524858509 : Int) * (-178524858509 : Int) * (4082413772453332471143849 : Int) = (31871125105658469703081 : Int) * 2020498397043 * 2020498397043 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) = N3.frac (31871125105658469703081) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082E0LogY ^ 2) = (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogY) := pow_two q11EdgeS005G022082E0LogY
  have hBridge39 : (q11EdgeS005G022082E0LogY ^ 2) = N3.frac (31871125105658469703081) (4082413772453332471143849) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4082413772453332471143849 - (31871125105658469703081 : Int) * 1) * (4082413772453332471143849 : Int) = (4050542647347674001440768 : Int) * 1 * 4082413772453332471143849 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2)) = N3.frac (4050542647347674001440768) (4082413772453332471143849) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (9353208873784479057634367031320602309914678861487850531335378602852317018058100450261905722024640629794086349378098690971379670291968818046741570512843084346243 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4082413772453332471143849 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (9280189011817719599755701262821484876098758767492800611400956185208173862870929235751046364406283275321707581822383393384399555636739032932107036440494107262976 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4050542647347674001440768 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829 : Int) * 4082413772453332471143849 * (9280189011817719599755701262821484876098758767492800611400956185208173862870929235751046364406283275321707581822383393384399555636739032932107036440494107262976 : Int) = (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829 : Int) * 9353208873784479057634367031320602309914678861487850531335378602852317018058100450261905722024640629794086349378098690971379670291968818046741570512843084346243 * (4050542647347674001440768 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))) = N3.frac (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829) (9280189011817719599755701262821484876098758767492800611400956185208173862870929235751046364406283275321707581822383393384399555636739032932107036440494107262976) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (9280189011817719599755701262821484876098758767492800611400956185208173862870929235751046364406283275321707581822383393384399555636739032932107036440494107262976 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829 : Int) * (4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 : Int) = (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829 : Int) * 1 * 9280189011817719599755701262821484876098758767492800611400956185208173862870929235751046364406283275321707581822383393384399555636739032932107036440494107262976 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2)))) = N3.frac (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829) (4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G022082E0LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082E0LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G022082E0LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082E0LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((230246692317 : Int) * 1099511627776 - (920986769267 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082E0LogUp - q11EdgeS005G022082E0LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (920986769267 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (920986769267 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (920986769267 : Int) = (1 : Int) * 1099511627776 * (920986769267 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082E0LogUp - q11EdgeS005G022082E0LogDown) / q11EdgeS005G022082E0LogDown) = N3.frac (1) (920986769267) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-7441992725679012201448661492721284546455211027991413928771490343271344003578484305454834567073943134856451188893591409890092614732698904 : Int) * 4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 - (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829 : Int) * 42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295) * (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) = (-45216163374931288236549839438813725292486121191625037523206726780429472490319119126724142963356009216222149709036394186214291450005749423239488205603095895863003 : Int) * 42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 * 4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) = N3.frac (-45216163374931288236549839438813725292486121191625037523206726780429472490319119126724142963356009216222149709036394186214291450005749423239488205603095895863003) (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082E0LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-45216163374931288236549839438813725292486121191625037523206726780429472490319119126724142963356009216222149709036394186214291450005749423239488205603095895863003 : Int) * 1 + (0 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) * (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) = (-45216163374931288236549839438813725292486121191625037523206726780429472490319119126724142963356009216222149709036394186214291450005749423239488205603095895863003 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) + ((q11EdgeS005G022082E0LogK : Rat) * L2.lo)) = N3.frac (-45216163374931288236549839438813725292486121191625037523206726780429472490319119126724142963356009216222149709036394186214291450005749423239488205603095895863003) (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-7441992725679012201448661492721284546455211027991413928771490343271344003578484305454834567073943134856451188893591409890092614732698904 : Int) * 4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 + (187103998240669227927620027491750323729911312163842867315473193880298353361803260329481224129677654586690733325453133290697215956216381170003528829 : Int) * 42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295) * (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) = (-45216163374910706796743365823741687089462028656014747278868704065024770438992286307854344604719766281567885167031858205548491605343772729484304403674395507691813 : Int) * 42003458144404031904544572505575337904791509794698566814088612794141541370726497111417813836384288927824657528978766740621626458382771295 * 4640094505908859799877850631410742438049379383746400305700478092604086931435464617875523182203141637660853790911191696692199777818369516466053518220247053631488 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) = N3.frac (-45216163374910706796743365823741687089462028656014747278868704065024770438992286307854344604719766281567885167031858205548491605343772729484304403674395507691813) (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (920986769267 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-45216163374910706796743365823741687089462028656014747278868704065024770438992286307854344604719766281567885167031858205548491605343772729484304403674395507691813 : Int) * 920986769267 + (1 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) * (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) = (-45216163374633607052923917254232987647256721488324156001403062052386693248853132233359929782031748906408967817912029507678108539084241362548113978952159242752293 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 * 920986769267 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) + ((q11EdgeS005G022082E0LogUp - q11EdgeS005G022082E0LogDown) / q11EdgeS005G022082E0LogDown)) = N3.frac (-45216163374633607052923917254232987647256721488324156001403062052386693248853132233359929782031748906408967817912029507678108539084241362548113978952159242752293) (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082E0LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-45216163374633607052923917254232987647256721488324156001403062052386693248853132233359929782031748906408967817912029507678108539084241362548113978952159242752293 : Int) * 1 + (0 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) * (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Int) = (-45216163374633607052923917254232987647256721488324156001403062052386693248853132233359929782031748906408967817912029507678108539084241362548113978952159242752293 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) + ((q11EdgeS005G022082E0LogUp - q11EdgeS005G022082E0LogDown) / q11EdgeS005G022082E0LogDown)) + ((q11EdgeS005G022082E0LogK : Rat) * L2.hi)) = N3.frac (-45216163374633607052923917254232987647256721488324156001403062052386693248853132233359929782031748906408967817912029507678108539084241362548113978952159242752293) (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Nat) := by decide +kernel
  have hInt114 : (-194806758710 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 ≤ (-45216163374931288236549839438813725292486121191625037523206726780429472490319119126724142963356009216222149709036394186214291450005749423239488205603095895863003 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-45216163374931288236549839438813725292486121191625037523206726780429472490319119126724142963356009216222149709036394186214291450005749423239488205603095895863003 : Int) * 1099511627776 < ((-194806758710 : Int)+1) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) + ((q11EdgeS005G022082E0LogK : Rat) * L2.lo))) = N3.frac (-194806758710) 1099511627776 := root129_rdn_cert (-194806758710 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 : Nat) := by decide +kernel
  have hInt118 : ((-194806758708 : Int)-1) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 < (-45216163374633607052923917254232987647256721488324156001403062052386693248853132233359929782031748906408967817912029507678108539084241362548113978952159242752293 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-45216163374633607052923917254232987647256721488324156001403062052386693248853132233359929782031748906408967817912029507678108539084241362548113978952159242752293 : Int) * 1099511627776 ≤ (-194806758708 : Int) * 255205197824987288993281784727590834092715866106052016813526295093224781228950553983153775021172790071346958500115543318070987780010323405632943502113587949731840 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) + ((q11EdgeS005G022082E0LogUp - q11EdgeS005G022082E0LogDown) / q11EdgeS005G022082E0LogDown)) + ((q11EdgeS005G022082E0LogK : Rat) * L2.hi))) = N3.frac (-194806758708) 1099511627776 := root129_rup_cert (-194806758708 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082E0LogPositive.lo = N3.frac (-97403379355) (549755813888) := by simp only [q11EdgeS005G022082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082E0LogPositive.hi = N3.frac (-48701689677) (274877906944) := by simp only [q11EdgeS005G022082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-194806758710 : Int) * 549755813888 = (-97403379355 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) + ((q11EdgeS005G022082E0LogK : Rat) * L2.lo))) = q11EdgeS005G022082E0LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-194806758708 : Int) * 274877906944 = (-48701689677 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082E0LogY * q11EdgeS005G022082E0LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082E0LogY) * q11EdgeS005G022082E0LogP6) / ((1 : Rat) - (q11EdgeS005G022082E0LogY ^ 2))))) + ((q11EdgeS005G022082E0LogUp - q11EdgeS005G022082E0LogDown) / q11EdgeS005G022082E0LogDown)) + ((q11EdgeS005G022082E0LogK : Rat) * L2.hi))) = q11EdgeS005G022082E0LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082E0LogValue : QI := ⟨((-97403379355 : Rat) / 549755813888), ((-48701689677 : Rat) / 274877906944)⟩
theorem q11EdgeS005G022082E0LogValue_exact : logI q11EdgeS005G022082E0LogArgument = q11EdgeS005G022082E0LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082E0LogArgument q11EdgeS005G022082E0LogK q11EdgeS005G022082E0LogPositive q11EdgeS005G022082E0LogValue q11EdgeS005G022082E0LogK_exact q11EdgeS005G022082E0LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E0LogArgument = N3.frac (2720115890011115228400650116533447204489361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082E0LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (2720115890011115228400650116533447204489361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082E0LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082E0LogPositive.lo = N3.frac (-97403379355) (549755813888) := by simp only [q11EdgeS005G022082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082E0LogPositive.hi = N3.frac (-48701689677) (274877906944) := by simp only [q11EdgeS005G022082E0LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082E0LogValue.lo = N3.frac (-97403379355) (549755813888) := by simp only [q11EdgeS005G022082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082E0LogValue.hi = N3.frac (-48701689677) (274877906944) := by simp only [q11EdgeS005G022082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-97403379355 : Int) * 549755813888 = (-97403379355 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082E0LogPositive.lo = q11EdgeS005G022082E0LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-48701689677 : Int) * 274877906944 = (-48701689677 : Int) * 274877906944 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082E0LogPositive.hi = q11EdgeS005G022082E0LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082E0AtanMagnitude : Rat := ((528269537295673309481 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082E0AtanReduced : Rat := ((528269537295673309481 : Rat) / 1562385095287500000000)
def q11EdgeS005G022082E0AtanRatio : Rat := ((550693053895193237924 : Rat) / 6777809918445673309481)
def q11EdgeS005G022082E0AtanDown : Rat := ((44667335273 : Rat) / 549755813888)
def q11EdgeS005G022082E0AtanUp : Rat := ((89334670547 : Rat) / 1099511627776)
def q11EdgeS005G022082E0AtanIndex : Nat := 1
theorem q11EdgeS005G022082E0AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082E0AtanArgument = q11EdgeS005G022082E0AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082E0AtanArgument = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 1562385095287500000000 ≤ (528269537295673309481 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G022082E0AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082E0AtanMagnitude = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (528269537295673309481 : Int) * 1562385095287500000000 = (528269537295673309481 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082E0AtanArgument = q11EdgeS005G022082E0AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082E0AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082E0AtanMagnitude = q11EdgeS005G022082E0AtanReduced := by
  have hBridge1 : q11EdgeS005G022082E0AtanMagnitude = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (528269537295673309481 : Int) * 1 ≤ (1 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082E0AtanReduced = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (528269537295673309481 : Int) * 1562385095287500000000 = (528269537295673309481 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082E0AtanMagnitude = q11EdgeS005G022082E0AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082E0AtanIndex_exact : atIdx q11EdgeS005G022082E0AtanReduced = q11EdgeS005G022082E0AtanIndex := by
  have hBridge1 : q11EdgeS005G022082E0AtanReduced = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 1562385095287500000000 ≤ (528269537295673309481 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G022082E0AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (528269537295673309481 : Int) * 8 < (3 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G022082E0AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G022082E0AtanIndex]
theorem q11EdgeS005G022082E0AtanRatio_exact : (q11EdgeS005G022082E0AtanReduced - (q11EdgeS005G022082E0AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082E0AtanReduced * ((q11EdgeS005G022082E0AtanIndex : Rat) / 4)) = q11EdgeS005G022082E0AtanRatio := by
  have hBridge1 : q11EdgeS005G022082E0AtanReduced = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G022082E0AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G022082E0AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G022082E0AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((528269537295673309481 : Int) * 4 - (1 : Int) * 1562385095287500000000) * (1562385095287500000000 : Int) = (137673263473798309481 : Int) * 1562385095287500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082E0AtanReduced - ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (137673263473798309481) (1562385095287500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (528269537295673309481 : Int) * (1 : Int) * (6249540381150000000000 : Int) = (528269537295673309481 : Int) * 1562385095287500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082E0AtanReduced * ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat))) = N3.frac (528269537295673309481) (6249540381150000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 6249540381150000000000 + (528269537295673309481 : Int) * 1) * (6249540381150000000000 : Int) = (6777809918445673309481 : Int) * 1 * 6249540381150000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082E0AtanReduced * ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat)))) = N3.frac (6777809918445673309481) (6249540381150000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (1562385095287500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (6249540381150000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6777809918445673309481 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (6777809918445673309481 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (137673263473798309481 : Int) * 6249540381150000000000 * (6777809918445673309481 : Int) = (550693053895193237924 : Int) * 1562385095287500000000 * (6777809918445673309481 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082E0AtanReduced - ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082E0AtanReduced * ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat))))) = N3.frac (550693053895193237924) (6777809918445673309481) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082E0AtanRatio = N3.frac (550693053895193237924) (6777809918445673309481) := by simp only [q11EdgeS005G022082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6777809918445673309481 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6777809918445673309481 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (550693053895193237924 : Int) * 6777809918445673309481 = (550693053895193237924 : Int) * 6777809918445673309481 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082E0AtanReduced - ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082E0AtanReduced * ((q11EdgeS005G022082E0AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082E0AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082E0AtanDown_exact : rdn q11EdgeS005G022082E0AtanRatio = q11EdgeS005G022082E0AtanDown := by
  have hBridge1 : q11EdgeS005G022082E0AtanRatio = N3.frac (550693053895193237924) (6777809918445673309481) := by simp only [q11EdgeS005G022082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6777809918445673309481 : Nat) := by decide +kernel
  have hInt3 : (89334670546 : Int) * 6777809918445673309481 ≤ (550693053895193237924 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (550693053895193237924 : Int) * 1099511627776 < ((89334670546 : Int)+1) * 6777809918445673309481 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082E0AtanRatio) = N3.frac (89334670546) 1099511627776 := root129_rdn_cert (89334670546 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (89334670546 : Int) * 549755813888 = (44667335273 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082E0AtanRatio) = q11EdgeS005G022082E0AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082E0AtanUp_exact : rup q11EdgeS005G022082E0AtanRatio = q11EdgeS005G022082E0AtanUp := by
  have hBridge1 : q11EdgeS005G022082E0AtanRatio = N3.frac (550693053895193237924) (6777809918445673309481) := by simp only [q11EdgeS005G022082E0AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6777809918445673309481 : Nat) := by decide +kernel
  have hInt3 : ((89334670547 : Int)-1) * 6777809918445673309481 < (550693053895193237924 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (550693053895193237924 : Int) * 1099511627776 ≤ (89334670547 : Int) * 6777809918445673309481 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082E0AtanRatio) = N3.frac (89334670547) 1099511627776 := root129_rup_cert (89334670547 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082E0AtanUp = N3.frac (89334670547) (1099511627776) := by simp only [q11EdgeS005G022082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (89334670547 : Int) * 1099511627776 = (89334670547 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082E0AtanRatio) = q11EdgeS005G022082E0AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082E0AtanH0 : Rat := ((792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087 : Rat) / (315 * 2 ^ 390))
def q11EdgeS005G022082E0AtanH1 : Rat := ((872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137 : Rat) / (315 * 2 ^ 312))
def q11EdgeS005G022082E0AtanH2 : Rat := ((1731080863694724525113247923418116222501879046498330988929186507270005567 : Rat) / (315 * 2 ^ 234))
def q11EdgeS005G022082E0AtanH3 : Rat := ((817896445890341753348539368221675481875843392445 : Rat) / (63 * 2 ^ 156))
def q11EdgeS005G022082E0AtanH4 : Rat := ((300599042397883174598293 : Rat) / (9 * 2 ^ 78))
def q11EdgeS005G022082E0AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082E0AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082E0AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082E0AtanP1 : Rat := ((1995170840390589984529 : Rat) / (1 * 2 ^ 78))
def q11EdgeS005G022082E0AtanP2 : Rat := ((3980706682344893095209184404734364459351841 : Rat) / (1 * 2 ^ 156))
def q11EdgeS005G022082E0AtanP3 : Rat := ((7942189896762497687950287136008676175895061952049323025557667889 : Rat) / (1 * 2 ^ 234))
def q11EdgeS005G022082E0AtanP4 : Rat := ((15846025690865285621468676342515525615323275053074910672911675330934649732361830089281 : Rat) / (1 * 2 ^ 312))
def q11EdgeS005G022082E0AtanP5 : Rat := ((31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649 : Rat) / (1 * 2 ^ 390))
def q11EdgeS005G022082E0AtanP6 : Rat := ((63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321 : Rat) / (1 * 2 ^ 468))
theorem q11EdgeS005G022082E0AtanH6_exact : hsum (-q11EdgeS005G022082E0AtanDown ^ 2) 6 0 = q11EdgeS005G022082E0AtanH6 := by
  have hBridge1 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge8 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (-1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082E0AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082E0AtanH5_exact : hsum (-q11EdgeS005G022082E0AtanDown ^ 2) 5 1 = q11EdgeS005G022082E0AtanH5 := by
  have hBridge1 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge8 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (-1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E0AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082E0AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-1995170840390589984529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH6)) = q11EdgeS005G022082E0AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E0AtanDown ^ 2) 5 0 q11EdgeS005G022082E0AtanH6 q11EdgeS005G022082E0AtanH5 q11EdgeS005G022082E0AtanH6_exact hBridge33
private theorem root158SharedFracBridge_480e5dce1bcb2465 : q11EdgeS005G022082E0AtanH4 = N3.frac (300599042397883174598293) (((9 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanH4_exact : hsum (-q11EdgeS005G022082E0AtanDown ^ 2) 4 2 = q11EdgeS005G022082E0AtanH4 := by
  have hBridge1 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge8 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (-1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E0AtanH4 = N3.frac (300599042397883174598293) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_480e5dce1bcb2465
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E0AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082E0AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-1995170840390589984529 : Int) * (1 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (-181379167308235453139 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH5) = N3.frac (-181379167308235453139) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 78 : Nat) : Int) + (-181379167308235453139 : Int) * 9) * (((9 * 2 ^ 78 : Nat) : Int) : Int) = (300599042397883174598293 : Int) * 9 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH5)) = N3.frac (300599042397883174598293) (((9 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (300599042397883174598293 : Int) * ((9 * 2 ^ 78 : Nat) : Int) = (300599042397883174598293 : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH5)) = q11EdgeS005G022082E0AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E0AtanDown ^ 2) 4 1 q11EdgeS005G022082E0AtanH5 q11EdgeS005G022082E0AtanH4 q11EdgeS005G022082E0AtanH5_exact hBridge33
private theorem root158SharedFracBridge_efeac24535208cce : q11EdgeS005G022082E0AtanH3 = N3.frac (817896445890341753348539368221675481875843392445) (((63 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanH3_exact : hsum (-q11EdgeS005G022082E0AtanDown ^ 2) 3 3 = q11EdgeS005G022082E0AtanH3 := by
  have hBridge1 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge8 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (-1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E0AtanH3 = N3.frac (817896445890341753348539368221675481875843392445) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_efeac24535208cce
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E0AtanH4 = N3.frac (300599042397883174598293) (((9 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_480e5dce1bcb2465
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-1995170840390589984529 : Int) * (300599042397883174598293 : Int) * (((9 * 2 ^ 156 : Nat) : Int) : Int) = (-599746444041591163004764311604816668659808997 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((9 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH4) = N3.frac (-599746444041591163004764311604816668659808997) (((9 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 156 : Nat) : Int) + (-599746444041591163004764311604816668659808997 : Int) * 7) * (((63 * 2 ^ 156 : Nat) : Int) : Int) = (817896445890341753348539368221675481875843392445 : Int) * 7 * ((9 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH4)) = N3.frac (817896445890341753348539368221675481875843392445) (((63 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (817896445890341753348539368221675481875843392445 : Int) * ((63 * 2 ^ 156 : Nat) : Int) = (817896445890341753348539368221675481875843392445 : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH4)) = q11EdgeS005G022082E0AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E0AtanDown ^ 2) 3 2 q11EdgeS005G022082E0AtanH4 q11EdgeS005G022082E0AtanH3 q11EdgeS005G022082E0AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cfab4adf42d5ad07 : q11EdgeS005G022082E0AtanH2 = N3.frac (1731080863694724525113247923418116222501879046498330988929186507270005567) (((315 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanH2_exact : hsum (-q11EdgeS005G022082E0AtanDown ^ 2) 2 4 = q11EdgeS005G022082E0AtanH2 := by
  have hBridge1 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge8 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (-1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E0AtanH2 = N3.frac (1731080863694724525113247923418116222501879046498330988929186507270005567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cfab4adf42d5ad07
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E0AtanH3 = N3.frac (817896445890341753348539368221675481875843392445) (((63 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_efeac24535208cce
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt23 : (-1995170840390589984529 : Int) * (817896445890341753348539368221675481875843392445 : Int) * (((63 * 2 ^ 234 : Nat) : Int) : Int) = (-1631843139299509864062110775138838303160082897721284594353919425483405 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((63 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH3) = N3.frac (-1631843139299509864062110775138838303160082897721284594353919425483405) (((63 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((63 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt27 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((63 * 2 ^ 234 : Nat) : Int) + (-1631843139299509864062110775138838303160082897721284594353919425483405 : Int) * 5) * (((315 * 2 ^ 234 : Nat) : Int) : Int) = (1731080863694724525113247923418116222501879046498330988929186507270005567 : Int) * 5 * ((63 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH3)) = N3.frac (1731080863694724525113247923418116222501879046498330988929186507270005567) (((315 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (1731080863694724525113247923418116222501879046498330988929186507270005567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) = (1731080863694724525113247923418116222501879046498330988929186507270005567 : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH3)) = q11EdgeS005G022082E0AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E0AtanDown ^ 2) 2 3 q11EdgeS005G022082E0AtanH3 q11EdgeS005G022082E0AtanH2 q11EdgeS005G022082E0AtanH3_exact hBridge33
private theorem root158SharedFracBridge_0afa1b3946c2a2c8 : q11EdgeS005G022082E0AtanH1 = N3.frac (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137) (((315 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanH1_exact : hsum (-q11EdgeS005G022082E0AtanDown ^ 2) 1 5 = q11EdgeS005G022082E0AtanH1 := by
  have hBridge1 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge8 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (-1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E0AtanH1 = N3.frac (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0afa1b3946c2a2c8
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E0AtanH2 = N3.frac (1731080863694724525113247923418116222501879046498330988929186507270005567) (((315 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_cfab4adf42d5ad07
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1995170840390589984529 : Int) * (1731080863694724525113247923418116222501879046498330988929186507270005567 : Int) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (-3453802061601871882107770364537278993247524310925806956225088116816735342067213300440273872943 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH2) = N3.frac (-3453802061601871882107770364537278993247524310925806956225088116816735342067213300440273872943) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 312 : Nat) : Int) + (-3453802061601871882107770364537278993247524310925806956225088116816735342067213300440273872943 : Int) * 3) * (((315 * 2 ^ 312 : Nat) : Int) : Int) = (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137 : Int) * 3 * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH2)) = N3.frac (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137) (((315 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137 : Int) * ((315 * 2 ^ 312 : Nat) : Int) = (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137 : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH2)) = q11EdgeS005G022082E0AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E0AtanDown ^ 2) 1 4 q11EdgeS005G022082E0AtanH2 q11EdgeS005G022082E0AtanH1 q11EdgeS005G022082E0AtanH2_exact hBridge33
private theorem root158SharedFracBridge_3f357aecc87a730a : q11EdgeS005G022082E0AtanH0 = N3.frac (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087) (((315 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanH0_exact : hsum (-q11EdgeS005G022082E0AtanDown ^ 2) 0 6 = q11EdgeS005G022082E0AtanH0 := by
  have hBridge1 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge6 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge8 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (-1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082E0AtanH0 = N3.frac (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f357aecc87a730a
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082E0AtanH1 = N3.frac (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137) (((315 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_0afa1b3946c2a2c8
  have hInt20 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((315 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt22 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt23 : (-1995170840390589984529 : Int) * (872634630640333904100225351306568080511768002436920055717366196341515574060148637294915269597137 : Int) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (-1741055169368607080205403707321521724344097811810368525052738155403362435396329111669117436127407677447391604892693473 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((315 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH1) = N3.frac (-1741055169368607080205403707321521724344097811810368525052738155403362435396329111669117436127407677447391604892693473) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt27 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt28 : ((1 : Int) * ((315 * 2 ^ 390 : Nat) : Int) + (-1741055169368607080205403707321521724344097811810368525052738155403362435396329111669117436127407677447391604892693473 : Int) * 1) * (((315 * 2 ^ 390 : Nat) : Int) : Int) = (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087 : Int) * 1 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH1)) = N3.frac (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087) (((315 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt31 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt32 : (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087 : Int) * ((315 * 2 ^ 390 : Nat) : Int) = (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087 : Int) * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082E0AtanDown ^ 2)) * q11EdgeS005G022082E0AtanH1)) = q11EdgeS005G022082E0AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082E0AtanDown ^ 2) 0 5 q11EdgeS005G022082E0AtanH1 q11EdgeS005G022082E0AtanH0 q11EdgeS005G022082E0AtanH1_exact hBridge33
theorem q11EdgeS005G022082E0AtanP0_exact : (q11EdgeS005G022082E0AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082E0AtanP0 := by
  have hBridge1 : q11EdgeS005G022082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082E0AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_f67e84c3be3539f7 : q11EdgeS005G022082E0AtanP1 = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanP1_exact : (q11EdgeS005G022082E0AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082E0AtanP1 := by
  have hBridge1 : q11EdgeS005G022082E0AtanP1 = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f67e84c3be3539f7
  have hBridge2 : q11EdgeS005G022082E0AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082E0AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge10 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (1995170840390589984529 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 1 * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E0AtanP0 * (q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1995170840390589984529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) = (1995170840390589984529 : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E0AtanP0 * (q11EdgeS005G022082E0AtanDown ^ 2)) = q11EdgeS005G022082E0AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0AtanDown ^ 2) 0 q11EdgeS005G022082E0AtanP0 q11EdgeS005G022082E0AtanP1 q11EdgeS005G022082E0AtanP0_exact hBridge19
private theorem root158SharedFracBridge_ecd74a6cc7ec8414 : q11EdgeS005G022082E0AtanP2 = N3.frac (3980706682344893095209184404734364459351841) (((1 * 2 ^ 156 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanP2_exact : (q11EdgeS005G022082E0AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082E0AtanP2 := by
  have hBridge1 : q11EdgeS005G022082E0AtanP2 = N3.frac (3980706682344893095209184404734364459351841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ecd74a6cc7ec8414
  have hBridge2 : q11EdgeS005G022082E0AtanP1 = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := root158SharedFracBridge_f67e84c3be3539f7
  have hBridge3 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge10 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1995170840390589984529 : Int) * (1995170840390589984529 : Int) * (((1 * 2 ^ 156 : Nat) : Int) : Int) = (3980706682344893095209184404734364459351841 : Int) * ((1 * 2 ^ 78 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E0AtanP1 * (q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (3980706682344893095209184404734364459351841) (((1 * 2 ^ 156 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3980706682344893095209184404734364459351841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) = (3980706682344893095209184404734364459351841 : Int) * ((1 * 2 ^ 156 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E0AtanP1 * (q11EdgeS005G022082E0AtanDown ^ 2)) = q11EdgeS005G022082E0AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0AtanDown ^ 2) 1 q11EdgeS005G022082E0AtanP1 q11EdgeS005G022082E0AtanP2 q11EdgeS005G022082E0AtanP1_exact hBridge19
private theorem root158SharedFracBridge_e20e5336edff991e : q11EdgeS005G022082E0AtanP3 = N3.frac (7942189896762497687950287136008676175895061952049323025557667889) (((1 * 2 ^ 234 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanP3_exact : (q11EdgeS005G022082E0AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082E0AtanP3 := by
  have hBridge1 : q11EdgeS005G022082E0AtanP3 = N3.frac (7942189896762497687950287136008676175895061952049323025557667889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e20e5336edff991e
  have hBridge2 : q11EdgeS005G022082E0AtanP2 = N3.frac (3980706682344893095209184404734364459351841) (((1 * 2 ^ 156 : Nat) : Int)) := root158SharedFracBridge_ecd74a6cc7ec8414
  have hBridge3 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge10 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 156 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 156 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3980706682344893095209184404734364459351841 : Int) * (1995170840390589984529 : Int) * (((1 * 2 ^ 234 : Nat) : Int) : Int) = (7942189896762497687950287136008676175895061952049323025557667889 : Int) * ((1 * 2 ^ 156 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E0AtanP2 * (q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (7942189896762497687950287136008676175895061952049323025557667889) (((1 * 2 ^ 234 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (7942189896762497687950287136008676175895061952049323025557667889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) = (7942189896762497687950287136008676175895061952049323025557667889 : Int) * ((1 * 2 ^ 234 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E0AtanP2 * (q11EdgeS005G022082E0AtanDown ^ 2)) = q11EdgeS005G022082E0AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0AtanDown ^ 2) 2 q11EdgeS005G022082E0AtanP2 q11EdgeS005G022082E0AtanP3 q11EdgeS005G022082E0AtanP2_exact hBridge19
private theorem root158SharedFracBridge_cdd220a776b0ff49 : q11EdgeS005G022082E0AtanP4 = N3.frac (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281) (((1 * 2 ^ 312 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanP4_exact : (q11EdgeS005G022082E0AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082E0AtanP4 := by
  have hBridge1 : q11EdgeS005G022082E0AtanP4 = N3.frac (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cdd220a776b0ff49
  have hBridge2 : q11EdgeS005G022082E0AtanP3 = N3.frac (7942189896762497687950287136008676175895061952049323025557667889) (((1 * 2 ^ 234 : Nat) : Int)) := root158SharedFracBridge_e20e5336edff991e
  have hBridge3 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge10 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 234 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 234 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (7942189896762497687950287136008676175895061952049323025557667889 : Int) * (1995170840390589984529 : Int) * (((1 * 2 ^ 312 : Nat) : Int) : Int) = (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281 : Int) * ((1 * 2 ^ 234 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E0AtanP3 * (q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281) (((1 * 2 ^ 312 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) = (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281 : Int) * ((1 * 2 ^ 312 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E0AtanP3 * (q11EdgeS005G022082E0AtanDown ^ 2)) = q11EdgeS005G022082E0AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0AtanDown ^ 2) 3 q11EdgeS005G022082E0AtanP3 q11EdgeS005G022082E0AtanP4 q11EdgeS005G022082E0AtanP3_exact hBridge19
private theorem root158SharedFracBridge_7c045f3cc8201b8c : q11EdgeS005G022082E0AtanP5 = N3.frac (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649) (((1 * 2 ^ 390 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanP5_exact : (q11EdgeS005G022082E0AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082E0AtanP5 := by
  have hBridge1 : q11EdgeS005G022082E0AtanP5 = N3.frac (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c045f3cc8201b8c
  have hBridge2 : q11EdgeS005G022082E0AtanP4 = N3.frac (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281) (((1 * 2 ^ 312 : Nat) : Int)) := root158SharedFracBridge_cdd220a776b0ff49
  have hBridge3 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge10 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 312 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 312 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (15846025690865285621468676342515525615323275053074910672911675330934649732361830089281 : Int) * (1995170840390589984529 : Int) * (((1 * 2 ^ 390 : Nat) : Int) : Int) = (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649 : Int) * ((1 * 2 ^ 312 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E0AtanP4 * (q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649) (((1 * 2 ^ 390 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) = (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649 : Int) * ((1 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E0AtanP4 * (q11EdgeS005G022082E0AtanDown ^ 2)) = q11EdgeS005G022082E0AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0AtanDown ^ 2) 4 q11EdgeS005G022082E0AtanP4 q11EdgeS005G022082E0AtanP5 q11EdgeS005G022082E0AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b7f16d5378c3f749 : q11EdgeS005G022082E0AtanP6 = N3.frac (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321) (((1 * 2 ^ 468 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanP6_exact : (q11EdgeS005G022082E0AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082E0AtanP6 := by
  have hBridge1 : q11EdgeS005G022082E0AtanP6 = N3.frac (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7f16d5378c3f749
  have hBridge2 : q11EdgeS005G022082E0AtanP5 = N3.frac (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649) (((1 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_7c045f3cc8201b8c
  have hBridge3 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (44667335273 : Int) * (44667335273 : Int) * (((1 * 2 ^ 78 : Nat) : Int) : Int) = (1995170840390589984529 : Int) * 549755813888 * 549755813888 := rfl
  have hBridge8 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082E0AtanDown ^ 2) = (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanDown) := pow_two q11EdgeS005G022082E0AtanDown
  have hBridge10 : (q11EdgeS005G022082E0AtanDown ^ 2) = N3.frac (1995170840390589984529) (((1 * 2 ^ 78 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 78 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 78 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (31615528394494571169666789459497445397847303014225935318512293529438791338515363517241288971242392478733649 : Int) * (1995170840390589984529 : Int) * (((1 * 2 ^ 468 : Nat) : Int) : Int) = (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321 : Int) * ((1 * 2 ^ 390 : Nat) : Int) * ((1 * 2 ^ 78 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082E0AtanP5 * (q11EdgeS005G022082E0AtanDown ^ 2)) = N3.frac (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321) (((1 * 2 ^ 468 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) = (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321 : Int) * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082E0AtanP5 * (q11EdgeS005G022082E0AtanDown ^ 2)) = q11EdgeS005G022082E0AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082E0AtanDown ^ 2) 5 q11EdgeS005G022082E0AtanP5 q11EdgeS005G022082E0AtanP6 q11EdgeS005G022082E0AtanP5_exact hBridge19
def q11EdgeS005G022082E0AtanSeries : QI := ⟨((139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677 : Rat) / (4095 * 2 ^ 507)), ((139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627 : Rat) / (4095 * 2 ^ 507))⟩
def q11EdgeS005G022082E0AtanShifted : QI := ⟨((53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Rat) / (390529632568359375 * 2 ^ 507)), ((53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G022082E0AtanPositive : QI := ⟨((53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Rat) / (390529632568359375 * 2 ^ 507)), ((53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Rat) / (390529632568359375 * 2 ^ 507))⟩
def q11EdgeS005G022082E0AtanValue : QI := ⟨((358495754241 : Rat) / 1099511627776), ((358495754243 : Rat) / 1099511627776)⟩
private theorem root158SharedFracBridge_66fc5083edc2bb91 : q11EdgeS005G022082E0AtanSeries.lo = N3.frac (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_c5f42e6a70378bb6 : q11EdgeS005G022082E0AtanSeries.hi = N3.frac (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627) (((4095 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanSeries_exact : atser q11EdgeS005G022082E0AtanRatio = q11EdgeS005G022082E0AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082E0AtanRatio q11EdgeS005G022082E0AtanDown q11EdgeS005G022082E0AtanUp q11EdgeS005G022082E0AtanH0 q11EdgeS005G022082E0AtanP6 q11EdgeS005G022082E0AtanSeries
    q11EdgeS005G022082E0AtanDown_exact q11EdgeS005G022082E0AtanUp_exact q11EdgeS005G022082E0AtanH0_exact q11EdgeS005G022082E0AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E0AtanDown = N3.frac (44667335273) (549755813888) := by simp only [q11EdgeS005G022082E0AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082E0AtanUp = N3.frac (89334670547) (1099511627776) := by simp only [q11EdgeS005G022082E0AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082E0AtanH0 = N3.frac (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087) (((315 * 2 ^ 390 : Nat) : Int)) := root158SharedFracBridge_3f357aecc87a730a
  have hBridge7 : q11EdgeS005G022082E0AtanP6 = N3.frac (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321) (((1 * 2 ^ 468 : Nat) : Int)) := root158SharedFracBridge_b7f16d5378c3f749
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (549755813888 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 549755813888 ≤ (44667335273 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082E0AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((315 * 2 ^ 390 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 390 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt14 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt15 : (44667335273 : Int) * (792603389749944093839340044711573732586063445880773036300784856874190388477987436814442490262352491641214228679692717087 : Int) * (((315 * 2 ^ 429 : Nat) : Int) : Int) = (35403481348477044472527975574186674496881741264406179996865356875040780862580381020472605801125536473845045977253926720741364909751 : Int) * 549755813888 * ((315 * 2 ^ 390 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanH0) = N3.frac (35403481348477044472527975574186674496881741264406179996865356875040780862580381020472605801125536473845045977253926720741364909751) (((315 * 2 ^ 429 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 468 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 468 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (44667335273 : Int) * (63078380356236293682505665607943304841347345216687891653452723374425229460410226496562832037464506129442281015772681924421716321 : Int) * (((1 * 2 ^ 507 : Nat) : Int) : Int) = (2817543163849823706327372380432028969324105941842270891084271123020375637978100467039840200727812792121161902633401384672531649552203090633 : Int) * 549755813888 * ((1 * 2 ^ 468 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanP6) = N3.frac (2817543163849823706327372380432028969324105941842270891084271123020375637978100467039840200727812792121161902633401384672531649552203090633) (((1 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (2817543163849823706327372380432028969324105941842270891084271123020375637978100467039840200727812792121161902633401384672531649552203090633 : Int) * 1 * (((13 * 2 ^ 507 : Nat) : Int) : Int) = (2817543163849823706327372380432028969324105941842270891084271123020375637978100467039840200727812792121161902633401384672531649552203090633 : Int) * ((1 * 2 ^ 507 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanP6) / (13 : Rat)) = N3.frac (2817543163849823706327372380432028969324105941842270891084271123020375637978100467039840200727812792121161902633401384672531649552203090633) (((13 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt30 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt32 : ((35403481348477044472527975574186674496881741264406179996865356875040780862580381020472605801125536473845045977253926720741364909751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) - (2817543163849823706327372380432028969324105941842270891084271123020375637978100467039840200727812792121161902633401384672531649552203090633 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanH0) - ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanP6) / (13 : Rat))) = N3.frac (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((315 * 2 ^ 429 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 315 429 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 314)
  have hInt35 : (((13 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt37 : ((35403481348477044472527975574186674496881741264406179996865356875040780862580381020472605801125536473845045977253926720741364909751 : Int) * ((13 * 2 ^ 507 : Nat) : Int) + (2817543163849823706327372380432028969324105941842270891084271123020375637978100467039840200727812792121161902633401384672531649552203090633 : Int) * ((315 * 2 ^ 429 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (139100593795862143248514914528906357677225598330266883963064605768291470914221682045506043566317831843131729483434794232796815427848539219635920236066096467 : Int) * ((315 * 2 ^ 429 : Nat) : Int) * ((13 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanH0) + ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanP6) / (13 : Rat))) = N3.frac (139100593795862143248514914528906357677225598330266883963064605768291470914221682045506043566317831843131729483434794232796815427848539219635920236066096467) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((89334670547 : Int) * 549755813888 - (44667335273 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 549755813888 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082E0AtanUp - q11EdgeS005G022082E0AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt47 : ((139100593795862143248514914528906357677225598330266883963064605768291470914221682045506043566317831843131729483434794232796815427848539219635920236066096467 : Int) * 1099511627776 + (1 : Int) * ((4095 * 2 ^ 507 : Nat) : Int)) * (((4095 * 2 ^ 507 : Nat) : Int) : Int) = (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanH0) + ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G022082E0AtanUp - q11EdgeS005G022082E0AtanDown)) = N3.frac (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627) (((4095 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082E0AtanSeries.lo = N3.frac (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66fc5083edc2bb91
  have hBridge52 : q11EdgeS005G022082E0AtanSeries.hi = N3.frac (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5f42e6a70378bb6
  have hInt53 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt54 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt55 : (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanH0) - ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanP6) / (13 : Rat))) = q11EdgeS005G022082E0AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt58 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt59 : (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) = (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanH0) + ((q11EdgeS005G022082E0AtanDown * q11EdgeS005G022082E0AtanP6) / (13 : Rat))) + (q11EdgeS005G022082E0AtanUp - q11EdgeS005G022082E0AtanDown)) = q11EdgeS005G022082E0AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_4de4b113d1697a0d : q11EdgeS005G022082E0AtanShifted.lo = N3.frac (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9961b2234ac91fd7 : q11EdgeS005G022082E0AtanShifted.hi = N3.frac (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanShifted_exact : atanS q11EdgeS005G022082E0AtanReduced = q11EdgeS005G022082E0AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082E0AtanReduced q11EdgeS005G022082E0AtanRatio q11EdgeS005G022082E0AtanIndex q11EdgeS005G022082E0AtanSeries q11EdgeS005G022082E0AtanShifted
    q11EdgeS005G022082E0AtanIndex_exact q11EdgeS005G022082E0AtanRatio_exact q11EdgeS005G022082E0AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082E0AtanSeries.lo = N3.frac (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_66fc5083edc2bb91
  have hBridge9 : q11EdgeS005G022082E0AtanSeries.hi = N3.frac (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627) (((4095 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_c5f42e6a70378bb6
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt12 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt13 : ((244978663126864154172 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (139100593795860368196321689139971371432625926152016209776321245137630087823414179208854117363023596743805270961375757900798156384976195524696702348118997677 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G022082E0AtanSeries.lo) = N3.frac (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((4095 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4095 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4094)
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : ((244978663126864154174 : Int) * ((4095 * 2 ^ 507 : Nat) : Int) + (139100593797422636450851827149451723968241591497019875832475379311109860532100819895904839979207560052609878851342446977296590833214366790486345715598476627 : Int) * 1000000000000000000000) * (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) = (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Int) * 1000000000000000000000 * ((4095 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G022082E0AtanSeries.hi) = N3.frac (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G022082E0AtanShifted.lo = N3.frac (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4de4b113d1697a0d
  have hBridge21 : q11EdgeS005G022082E0AtanShifted.hi = N3.frac (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9961b2234ac91fd7
  have hInt22 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt23 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt24 : (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G022082E0AtanSeries.lo) = q11EdgeS005G022082E0AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt27 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt28 : (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G022082E0AtanSeries.hi) = q11EdgeS005G022082E0AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G022082E0AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_5828f7467c769254 : q11EdgeS005G022082E0AtanPositive.lo = N3.frac (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_05331f30c3242475 : q11EdgeS005G022082E0AtanPositive.hi = N3.frac (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := by simp only [q11EdgeS005G022082E0AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082E0AtanPositive_exact : atanP q11EdgeS005G022082E0AtanMagnitude = q11EdgeS005G022082E0AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082E0AtanMagnitude q11EdgeS005G022082E0AtanReduced q11EdgeS005G022082E0AtanShifted q11EdgeS005G022082E0AtanPositive
    q11EdgeS005G022082E0AtanReduced_exact q11EdgeS005G022082E0AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E0AtanMagnitude = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (528269537295673309481 : Int) * 1 ≤ (1 : Int) * 1562385095287500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082E0AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082E0AtanShifted.lo = N3.frac (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_4de4b113d1697a0d
  have hBridge10 : q11EdgeS005G022082E0AtanShifted.hi = N3.frac (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_9961b2234ac91fd7
  have hBridge11 : q11EdgeS005G022082E0AtanPositive.lo = N3.frac (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5828f7467c769254
  have hBridge12 : q11EdgeS005G022082E0AtanPositive.hi = N3.frac (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05331f30c3242475
  have hInt13 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt14 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt15 : (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082E0AtanShifted.lo = q11EdgeS005G022082E0AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt18 : (((390529632568359375 * 2 ^ 507 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt19 : (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) = (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082E0AtanShifted.hi = q11EdgeS005G022082E0AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082E0AtanValue_exact : atanI q11EdgeS005G022082E0AtanArgument = q11EdgeS005G022082E0AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082E0AtanArgument q11EdgeS005G022082E0AtanMagnitude q11EdgeS005G022082E0AtanPositive q11EdgeS005G022082E0AtanValue
    q11EdgeS005G022082E0AtanMagnitude_exact q11EdgeS005G022082E0AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E0AtanArgument = N3.frac (528269537295673309481) (1562385095287500000000) := by simp only [q11EdgeS005G022082E0AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (1562385095287500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 1562385095287500000000 ≤ (528269537295673309481 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G022082E0AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082E0AtanPositive.lo = N3.frac (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_5828f7467c769254
  have hBridge10 : q11EdgeS005G022082E0AtanPositive.hi = N3.frac (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459) (((390529632568359375 * 2 ^ 507 : Nat) : Int)) := root158SharedFracBridge_05331f30c3242475
  have hInt11 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt12 : (358495754241 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) ≤ (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 52333167124151310557604474065981164426658586711958242064307486909174521985011982122246847809060435248491499220067148431438926675006086098392062569639263073908859393277952 rfl
  have hInt13 : (53351420169851684729723731196270209070395499859064450985230458270102981712516026640592930122084626554866563471457255404036139580469312742629343024761074292610551549909277 : Int) * 1099511627776 < ((358495754241 : Int)+1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 111296404889211738242493326330857440655459933533968885779126084286548963076964852621979116889115559911821989201592501114248874418199488664222443295576736926091140606722047 rfl
  have hBridge14 : (rdn q11EdgeS005G022082E0AtanPositive.lo) = N3.frac (358495754241) 1099511627776 := root129_rdn_cert (358495754241 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((390529632568359375 * 2 ^ 507) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 390529632568359375 507 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 390529632568359374)
  have hInt16 : ((358495754243 : Int)-1) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) < (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 52519295196832895253799726528207062109446787192213574422258026830651528106194430677763973788250578496059909259939702343225853556338405828586916254023143340815946228957183 rfl
  have hInt17 : (53351420170000674241019211814894899696615048310295642124394990393972652426779729480830858664949513004506822030985013136668094915794818479879673568456682577107399213983459 : Int) * 1099511627776 ≤ (358495754243 : Int) * ((390529632568359375 * 2 ^ 507 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 111110276816530153546298073868631542972671733053713553421175544365071956955782404066461990909925416664253579161719947202461947536867168934027589611192856659184053771042816 rfl
  have hBridge18 : (rup q11EdgeS005G022082E0AtanPositive.hi) = N3.frac (358495754243) 1099511627776 := root129_rup_cert (358495754243 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G022082E0AtanValue.lo = N3.frac (358495754241) (1099511627776) := by simp only [q11EdgeS005G022082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G022082E0AtanValue.hi = N3.frac (358495754243) (1099511627776) := by simp only [q11EdgeS005G022082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (358495754241 : Int) * 1099511627776 = (358495754241 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G022082E0AtanPositive.lo) = q11EdgeS005G022082E0AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (358495754243 : Int) * 1099511627776 = (358495754243 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G022082E0AtanPositive.hi) = q11EdgeS005G022082E0AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G022082E0 : EV := ⟨⟨((-20028661745 : Rat) / 549755813888), ((-40057323487 : Rat) / 1099511627776)⟩, ⟨((-97403379355 : Rat) / 1099511627776), ((-48701689677 : Rat) / 549755813888)⟩, ⟨((358495754241 : Rat) / 1099511627776), ((358495754243 : Rat) / 1099511627776)⟩⟩
theorem q11EdgeS005G022082E0AtU_exact : edge q11EdgeS005G022082E0U q11EdgeS005G022082Y = q11EdgeS005G022082E0 := by
  refine q11Edge082_exact q11EdgeS005G022082E0U q11EdgeS005G022082Y q11EdgeS005G022082E0LogArgument q11EdgeS005G022082E0AtanArgument q11EdgeS005G022082E0LogValue q11EdgeS005G022082E0AtanValue q11EdgeS005G022082E0
    q11EdgeS005G022082E0LogArgument_exact q11EdgeS005G022082E0AtanArgument_exact q11EdgeS005G022082E0LogValue_exact q11EdgeS005G022082E0AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082E0U = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082E0U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1802050350894318845000 ≤ (528269537295673309481 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G022082E0U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082E0LogValue.lo = N3.frac (-97403379355) (549755813888) := by simp only [q11EdgeS005G022082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082E0LogValue.hi = N3.frac (-48701689677) (274877906944) := by simp only [q11EdgeS005G022082E0LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-97403379355 : Int) * (1099511627776 : Int) = (-97403379355 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.lo) = N3.frac (-97403379355) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-48701689677 : Int) * (549755813888 : Int) = (-48701689677 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.hi) = N3.frac (-48701689677) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082E0AtanValue.lo = N3.frac (358495754241) (1099511627776) := by simp only [q11EdgeS005G022082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082E0AtanValue.hi = N3.frac (358495754243) (1099511627776) := by simp only [q11EdgeS005G022082E0AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-97403379355 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1196915007131 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.lo) - (1 : Rat)) = N3.frac (-1196915007131) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (528269537295673309481 : Int) * (-1196915007131 : Int) * (1981375314646124490616702238720000 : Int) = (-632293736999340889672897484909011 : Int) * 1802050350894318845000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.lo) - (1 : Rat))) = N3.frac (-632293736999340889672897484909011) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (358495754241 : Int) * (12383595716538278066354388992 : Int) = (3500677644687431045245546875 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.lo) = N3.frac (3500677644687431045245546875) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (1981375314646124490616702238720000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-632293736999340889672897484909011 : Int) * 12383595716538278066354388992 + (3500677644687431045245546875 : Int) * 1981375314646124490616702238720000) * (1981375314646124490616702238720000 : Int) = (-72185313849351922433609984909011 : Int) * 1981375314646124490616702238720000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.lo)) = N3.frac (-72185313849351922433609984909011) (1981375314646124490616702238720000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-48701689677 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-598457503565 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.hi) - (1 : Rat)) = N3.frac (-598457503565) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (198137531464612449061670223872000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (528269537295673309481 : Int) * (-598457503565 : Int) * (198137531464612449061670223872000 : Int) = (-63229373699881262013560181159953 : Int) * 1802050350894318845000 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.hi) - (1 : Rat))) = N3.frac (-63229373699881262013560181159953) (198137531464612449061670223872000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (358495754243 : Int) * (12383595716538278066354388992 : Int) = (3500677644706960858936640625 : Int) * 360410070178863769 * 1099511627776 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.hi) = N3.frac (3500677644706960858936640625) (12383595716538278066354388992) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (198137531464612449061670223872000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (12383595716538278066354388992 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (198137531464612449061670223872000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-63229373699881262013560181159953 : Int) * 12383595716538278066354388992 + (3500677644706960858936640625 : Int) * 198137531464612449061670223872000) * (198137531464612449061670223872000 : Int) = (-7218531384569888270573931159953 : Int) * 198137531464612449061670223872000 * 12383595716538278066354388992 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.hi)) = N3.frac (-7218531384569888270573931159953) (198137531464612449061670223872000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (1981375314646124490616702238720000 : Nat) := by decide +kernel
  have hInt79 : (-40057323490 : Int) * 1981375314646124490616702238720000 ≤ (-72185313849351922433609984909011 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-72185313849351922433609984909011 : Int) * 1099511627776 < ((-40057323490 : Int)+1) * 1981375314646124490616702238720000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.lo))) = N3.frac (-40057323490) 1099511627776 := root129_rdn_cert (-40057323490 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (198137531464612449061670223872000 : Nat) := by decide +kernel
  have hInt83 : ((-40057323487 : Int)-1) * 198137531464612449061670223872000 < (-7218531384569888270573931159953 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-7218531384569888270573931159953 : Int) * 1099511627776 ≤ (-40057323487 : Int) * 198137531464612449061670223872000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.hi))) = N3.frac (-40057323487) 1099511627776 := root129_rup_cert (-40057323487 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082E0.g.lo = N3.frac (-20028661745) (549755813888) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-40057323490 : Int) * 549755813888 = (-20028661745 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.lo))) = q11EdgeS005G022082E0.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082E0.g.hi = N3.frac (-40057323487) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-40057323487 : Int) * 1099511627776 = (-40057323487 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082E0U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082E0AtanValue.hi))) = q11EdgeS005G022082E0.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082E0.l.lo = N3.frac (-97403379355) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-97403379355 : Int) * 1099511627776 = (-97403379355 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.lo) = q11EdgeS005G022082E0.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082E0.l.hi = N3.frac (-48701689677) (549755813888) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-48701689677 : Int) * 549755813888 = (-48701689677 : Int) * 549755813888 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082E0LogValue.hi) = q11EdgeS005G022082E0.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082E0.a.lo = N3.frac (358495754241) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (358495754241 : Int) * 1099511627776 = (358495754241 : Int) * 1099511627776 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082E0AtanValue.lo = q11EdgeS005G022082E0.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082E0.a.hi = N3.frac (358495754243) (1099511627776) := by simp only [q11EdgeS005G022082E0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (358495754243 : Int) * 1099511627776 = (358495754243 : Int) * 1099511627776 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082E0AtanValue.hi = q11EdgeS005G022082E0.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082E0_exact : edge (q11EdgeS005G022082X) q11EdgeS005G022082Y = q11EdgeS005G022082E0 := by
  rw [q11EdgeS005G022082E0U_exact]
  exact q11EdgeS005G022082E0AtU_exact

end Li2Lean.P0.Q11Data
end
