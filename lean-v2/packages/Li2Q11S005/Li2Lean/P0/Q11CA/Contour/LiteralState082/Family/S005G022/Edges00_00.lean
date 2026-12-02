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

def q11EdgeS005G022082P00U : Rat := ((77756949572093598231 : Rat) / 1802050350894318845000)
def q11EdgeS005G022082P00LogArgument : Rat := ((2447093329183287561516696049574892846329361 : Rat) / 3247385467158337676087497696522134025000000)
def q11EdgeS005G022082P00AtanArgument : Rat := ((25918983190697866077 : Rat) / 520795031762500000000)
theorem q11EdgeS005G022082P00U_exact : q11EdgeS005G022082X - pinnedEdge 0 = q11EdgeS005G022082P00U := by
  have hBridge1 : q11EdgeS005G022082X = N3.frac (528269537295673309481) (1802050350894318845000) := by simp only [q11EdgeS005G022082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 0 = N3.frac (8) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((528269537295673309481 : Int) * 32 - (8 : Int) * 1802050350894318845000) * (1802050350894318845000 : Int) = (77756949572093598231 : Int) * 1802050350894318845000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082X - pinnedEdge 0) = N3.frac (77756949572093598231) (1802050350894318845000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G022082P00U = N3.frac (77756949572093598231) (1802050350894318845000) := by simp only [q11EdgeS005G022082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (77756949572093598231 : Int) * 1802050350894318845000 = (77756949572093598231 : Int) * 1802050350894318845000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G022082X - pinnedEdge 0) = q11EdgeS005G022082P00U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G022082P00LogArgument_exact : q11EdgeS005G022082P00U ^ 2 + q11EdgeS005G022082Y ^ 2 = q11EdgeS005G022082P00LogArgument := by
  have hBridge1 : q11EdgeS005G022082P00U = N3.frac (77756949572093598231) (1802050350894318845000) := by simp only [q11EdgeS005G022082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (77756949572093598231 : Int) * (77756949572093598231 : Int) * (3247385467158337676087497696522134025000000 : Int) = (6046143206757106809039799574892846329361 : Int) * 1802050350894318845000 * 1802050350894318845000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00U * q11EdgeS005G022082P00U) = N3.frac (6046143206757106809039799574892846329361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00U ^ 2) = (q11EdgeS005G022082P00U * q11EdgeS005G022082P00U) := pow_two q11EdgeS005G022082P00U
  have hBridge8 : (q11EdgeS005G022082P00U ^ 2) = N3.frac (6046143206757106809039799574892846329361) (3247385467158337676087497696522134025000000) := hBridge7.trans hBridge6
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
  have hInt20 : ((6046143206757106809039799574892846329361 : Int) * 129895418686333507043499907860885361 + (97641887439061218188306250000000000 : Int) * 3247385467158337676087497696522134025000000) * (3247385467158337676087497696522134025000000 : Int) = (2447093329183287561516696049574892846329361 : Int) * 3247385467158337676087497696522134025000000 * 129895418686333507043499907860885361 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G022082P00U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G022082P00LogArgument = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2447093329183287561516696049574892846329361 : Int) * 3247385467158337676087497696522134025000000 = (2447093329183287561516696049574892846329361 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G022082P00U ^ 2) + (q11EdgeS005G022082Y ^ 2)) = q11EdgeS005G022082P00LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G022082P00AtanArgument_exact : q11EdgeS005G022082P00U / q11EdgeS005G022082Y = q11EdgeS005G022082P00AtanArgument := by
  have hBridge1 : q11EdgeS005G022082P00U = N3.frac (77756949572093598231) (1802050350894318845000) := by simp only [q11EdgeS005G022082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082Y = N3.frac (312477019057500000) (360410070178863769) := by simp only [q11EdgeS005G022082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (312477019057500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (77756949572093598231 : Int) * 360410070178863769 * (520795031762500000000 : Int) = (25918983190697866077 : Int) * 1802050350894318845000 * (312477019057500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P00U / q11EdgeS005G022082Y) = N3.frac (25918983190697866077) (520795031762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G022082P00AtanArgument = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (25918983190697866077 : Int) * 520795031762500000000 = (25918983190697866077 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P00U / q11EdgeS005G022082Y) = q11EdgeS005G022082P00AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G022082P00LogK : Int := 0
def q11EdgeS005G022082P00LogDown : Rat := ((51784112113 : Rat) / 68719476736)
def q11EdgeS005G022082P00LogUp : Rat := ((828545793809 : Rat) / 1099511627776)
def q11EdgeS005G022082P00LogY : Rat := ((-16935364623 : Rat) / 120503588849)
theorem q11EdgeS005G022082P00LogK_exact : logRed q11EdgeS005G022082P00LogArgument = q11EdgeS005G022082P00LogK := by
  have hBridge1 : q11EdgeS005G022082P00LogArgument = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (3247385467158337676087497696522134025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (294905134278520911532901870344078210384241 : Int) * 2447093329183287561516696049574892846329361 + (-222228126021136470308765139478045007206010 : Int) * 3247385467158337676087497696522134025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G022082P00LogArgument.num = (2447093329183287561516696049574892846329361 : Int) ∧ q11EdgeS005G022082P00LogArgument.den = (3247385467158337676087497696522134025000000 : Nat) := N3.canonical hInt2 (294905134278520911532901870344078210384241) (-222228126021136470308765139478045007206010) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 140 ≤ 2447093329183287561516696049574892846329361 := by decide +kernel
  have hInt6 : (2447093329183287561516696049574892846329361 : Nat) < 2 ^ (140 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 2447093329183287561516696049574892846329361 = 140 := N3.log2 hInt5 hInt6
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
  have hInt22 : (2447093329183287561516696049574892846329361 : Int) * 2 * (1623692733579168838043748848261067012500000 : Int) = (2447093329183287561516696049574892846329361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge23 : (q11EdgeS005G022082P00LogArgument / pow2z (-1 : Int)) = N3.frac (2447093329183287561516696049574892846329361) (1623692733579168838043748848261067012500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge17).trans (N3.div hInt18 hInt21 hInt19 hInt20 hInt22)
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
  have hInt42 : (4 : Int) * 1623692733579168838043748848261067012500000 < (2447093329183287561516696049574892846329361 : Int) * 3 := by decide +kernel
  have hBridge43 : ((4 : Rat) / (3 : Rat)) < (q11EdgeS005G022082P00LogArgument / pow2z (-1 : Int)) := by simpa only [hBridge31, hBridge23] using N3.lt hInt40 hInt41 hInt42
  have hInt44 : (140 : Int) - 141 = -1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G022082P00LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G022082P00LogArgument.den : Int) = -1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 2447093329183287561516696049574892846329361 : Int) - (Nat.log2 3247385467158337676087497696522134025000000 : Int)) = -1
    rw [hBridge7, hBridge10]
    exact hInt44
  exact root129_logRed_upper q11EdgeS005G022082P00LogArgument (-1) he hBridge43
theorem q11EdgeS005G022082P00LogDown_exact : rdn (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK) = q11EdgeS005G022082P00LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogArgument = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2447093329183287561516696049574892846329361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (2447093329183287561516696049574892846329361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK) = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : (828545793808 : Int) * 3247385467158337676087497696522134025000000 ≤ (2447093329183287561516696049574892846329361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2447093329183287561516696049574892846329361 : Int) * 1099511627776 < ((828545793808 : Int)+1) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK)) = N3.frac (828545793808) 1099511627776 := root129_rdn_cert (828545793808 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P00LogDown = N3.frac (51784112113) (68719476736) := by simp only [q11EdgeS005G022082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (828545793808 : Int) * 68719476736 = (51784112113 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK)) = q11EdgeS005G022082P00LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P00LogUp_exact : rup (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK) = q11EdgeS005G022082P00LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G022082P00LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G022082P00LogK]
  have hBridge8 : pow2z q11EdgeS005G022082P00LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogArgument = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (3247385467158337676087497696522134025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2447093329183287561516696049574892846329361 : Int) * 1 * (3247385467158337676087497696522134025000000 : Int) = (2447093329183287561516696049574892846329361 : Int) * 3247385467158337676087497696522134025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK) = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (3247385467158337676087497696522134025000000 : Nat) := by decide +kernel
  have hInt17 : ((828545793809 : Int)-1) * 3247385467158337676087497696522134025000000 < (2447093329183287561516696049574892846329361 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (2447093329183287561516696049574892846329361 : Int) * 1099511627776 ≤ (828545793809 : Int) * 3247385467158337676087497696522134025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK)) = N3.frac (828545793809) 1099511627776 := root129_rup_cert (828545793809 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G022082P00LogUp = N3.frac (828545793809) (1099511627776) := by simp only [q11EdgeS005G022082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (828545793809 : Int) * 1099511627776 = (828545793809 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G022082P00LogArgument / pow2z q11EdgeS005G022082P00LogK)) = q11EdgeS005G022082P00LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G022082P00LogY_exact : logCoordinate q11EdgeS005G022082P00LogDown = q11EdgeS005G022082P00LogY := by
  have hBridge1 : q11EdgeS005G022082P00LogDown = N3.frac (51784112113) (68719476736) := by simp only [q11EdgeS005G022082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((51784112113 : Int) * 1 - (1 : Int) * 68719476736) * (68719476736 : Int) = (-16935364623 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G022082P00LogDown - (1 : Rat)) = N3.frac (-16935364623) (68719476736) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((51784112113 : Int) * 1 + (1 : Int) * 68719476736) * (68719476736 : Int) = (120503588849 : Int) * 68719476736 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G022082P00LogDown + (1 : Rat)) = N3.frac (120503588849) (68719476736) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-16935364623 : Int) * 68719476736 * (120503588849 : Int) = (-16935364623 : Int) * 68719476736 * (120503588849 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G022082P00LogDown - (1 : Rat)) / (q11EdgeS005G022082P00LogDown + (1 : Rat))) = N3.frac (-16935364623) (120503588849) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G022082P00LogDown = ((q11EdgeS005G022082P00LogDown - (1 : Rat)) / (q11EdgeS005G022082P00LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G022082P00LogDown = N3.frac (-16935364623) (120503588849) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-16935364623 : Int) * 120503588849 = (-16935364623 : Int) * 120503588849 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G022082P00LogDown = q11EdgeS005G022082P00LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G022082P00LogH0 : Rat := ((35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596 : Rat) / 35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055)
def q11EdgeS005G022082P00LogH1 : Rat := ((2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687 : Rat) / 7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165)
def q11EdgeS005G022082P00LogH2 : Rat := ((34164181721807167113717894635765893637428168020637880661072010495136 : Rat) / 168407945349015593496324298210780101971013266443955024022032250492055)
def q11EdgeS005G022082P00LogH3 : Rat := ((336528304589128059766301165700185727403820305 : Rat) / 2319490565471801439781440698903859132254625611)
def q11EdgeS005G022082P00LogH4 : Rat := ((162313523354602847981972 : Rat) / 1437590377623394877335299)
def q11EdgeS005G022082P00LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P00LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P00LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P00LogP1 : Rat := ((286806574913959932129 : Rat) / 14521114925488837144801)
def q11EdgeS005G022082P00LogP2 : Rat := ((82258011413876910649704789629246286472641 : Rat) / 210862778679254676343767336263987193841329601)
def q11EdgeS005G022082P00LogP3 : Rat := ((23592138512847459330039393411119244448872868999894259175382689 : Rat) / 3061962642709374427205896331105092763109332117162818618582404554401)
def q11EdgeS005G022082P00LogP4 : Rat := ((6766380441765504109032964633094175818772620169828086198052439395106983946041514881 : Rat) / 44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201)
def q11EdgeS005G022082P00LogP5 : Rat := ((1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649 : Rat) / 645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001)
def q11EdgeS005G022082P00LogP6 : Rat := ((556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721 : Rat) / 9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801)
theorem q11EdgeS005G022082P00LogH6_exact : hsum (q11EdgeS005G022082P00LogY ^ 2) 6 0 = q11EdgeS005G022082P00LogH6 := by
  have hBridge1 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge8 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G022082P00LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G022082P00LogH5_exact : hsum (q11EdgeS005G022082P00LogY ^ 2) 5 1 = q11EdgeS005G022082P00LogH5 := by
  have hBridge1 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge8 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P00LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P00LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286806574913959932129 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 14521114925488837144801 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH6)) = q11EdgeS005G022082P00LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 5 0 q11EdgeS005G022082P00LogH6 q11EdgeS005G022082P00LogH5 q11EdgeS005G022082P00LogH6_exact hBridge32
theorem q11EdgeS005G022082P00LogH4_exact : hsum (q11EdgeS005G022082P00LogY ^ 2) 4 2 = q11EdgeS005G022082P00LogH4 := by
  have hBridge1 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge8 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogH4 = N3.frac (162313523354602847981972) (1437590377623394877335299) := by simp only [q11EdgeS005G022082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P00LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P00LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (159732264180377208592811 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286806574913959932129 : Int) * (1 : Int) * (159732264180377208592811 : Int) = (286806574913959932129 : Int) * 14521114925488837144801 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH5) = N3.frac (286806574913959932129) (159732264180377208592811) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (159732264180377208592811 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1437590377623394877335299 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 159732264180377208592811 + (286806574913959932129 : Int) * 9) * (1437590377623394877335299 : Int) = (162313523354602847981972 : Int) * 9 * 159732264180377208592811 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH5)) = N3.frac (162313523354602847981972) (1437590377623394877335299) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1437590377623394877335299 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1437590377623394877335299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (162313523354602847981972 : Int) * 1437590377623394877335299 = (162313523354602847981972 : Int) * 1437590377623394877335299 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH5)) = q11EdgeS005G022082P00LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 4 1 q11EdgeS005G022082P00LogH5 q11EdgeS005G022082P00LogH4 q11EdgeS005G022082P00LogH5_exact hBridge32
theorem q11EdgeS005G022082P00LogH3_exact : hsum (q11EdgeS005G022082P00LogY ^ 2) 3 3 = q11EdgeS005G022082P00LogH3 := by
  have hBridge1 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge8 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogH3 = N3.frac (336528304589128059766301165700185727403820305) (2319490565471801439781440698903859132254625611) := by simp only [q11EdgeS005G022082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P00LogH4 = N3.frac (162313523354602847981972) (1437590377623394877335299) := by simp only [q11EdgeS005G022082P00LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1437590377623394877335299 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2319490565471801439781440698903859132254625611 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286806574913959932129 : Int) * (162313523354602847981972 : Int) * (2319490565471801439781440698903859132254625611 : Int) = (5172509521727854083238208713920137081730932 : Int) * 14521114925488837144801 * 1437590377623394877335299 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH4) = N3.frac (5172509521727854083238208713920137081730932) (2319490565471801439781440698903859132254625611) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2319490565471801439781440698903859132254625611 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2319490565471801439781440698903859132254625611 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2319490565471801439781440698903859132254625611 + (5172509521727854083238208713920137081730932 : Int) * 7) * (2319490565471801439781440698903859132254625611 : Int) = (336528304589128059766301165700185727403820305 : Int) * 7 * 2319490565471801439781440698903859132254625611 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH4)) = N3.frac (336528304589128059766301165700185727403820305) (2319490565471801439781440698903859132254625611) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (2319490565471801439781440698903859132254625611 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (2319490565471801439781440698903859132254625611 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (336528304589128059766301165700185727403820305 : Int) * 2319490565471801439781440698903859132254625611 = (336528304589128059766301165700185727403820305 : Int) * 2319490565471801439781440698903859132254625611 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH4)) = q11EdgeS005G022082P00LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 3 2 q11EdgeS005G022082P00LogH4 q11EdgeS005G022082P00LogH3 q11EdgeS005G022082P00LogH4_exact hBridge32
theorem q11EdgeS005G022082P00LogH2_exact : hsum (q11EdgeS005G022082P00LogY ^ 2) 2 4 = q11EdgeS005G022082P00LogH2 := by
  have hBridge1 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge8 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogH2 = N3.frac (34164181721807167113717894635765893637428168020637880661072010495136) (168407945349015593496324298210780101971013266443955024022032250492055) := by simp only [q11EdgeS005G022082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P00LogH3 = N3.frac (336528304589128059766301165700185727403820305) (2319490565471801439781440698903859132254625611) := by simp only [q11EdgeS005G022082P00LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2319490565471801439781440698903859132254625611 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (33681589069803118699264859642156020394202653288791004804406450098411 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286806574913959932129 : Int) * (336528304589128059766301165700185727403820305 : Int) * (33681589069803118699264859642156020394202653288791004804406450098411 : Int) = (96518530400809682890606998721974648645102946369375171333112079345 : Int) * 14521114925488837144801 * 2319490565471801439781440698903859132254625611 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH3) = N3.frac (96518530400809682890606998721974648645102946369375171333112079345) (33681589069803118699264859642156020394202653288791004804406450098411) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (33681589069803118699264859642156020394202653288791004804406450098411 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (168407945349015593496324298210780101971013266443955024022032250492055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 33681589069803118699264859642156020394202653288791004804406450098411 + (96518530400809682890606998721974648645102946369375171333112079345 : Int) * 5) * (168407945349015593496324298210780101971013266443955024022032250492055 : Int) = (34164181721807167113717894635765893637428168020637880661072010495136 : Int) * 5 * 33681589069803118699264859642156020394202653288791004804406450098411 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH3)) = N3.frac (34164181721807167113717894635765893637428168020637880661072010495136) (168407945349015593496324298210780101971013266443955024022032250492055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (168407945349015593496324298210780101971013266443955024022032250492055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (168407945349015593496324298210780101971013266443955024022032250492055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34164181721807167113717894635765893637428168020637880661072010495136 : Int) * 168407945349015593496324298210780101971013266443955024022032250492055 = (34164181721807167113717894635765893637428168020637880661072010495136 : Int) * 168407945349015593496324298210780101971013266443955024022032250492055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH3)) = q11EdgeS005G022082P00LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 2 3 q11EdgeS005G022082P00LogH3 q11EdgeS005G022082P00LogH2 q11EdgeS005G022082P00LogH3_exact hBridge32
theorem q11EdgeS005G022082P00LogH1_exact : hsum (q11EdgeS005G022082P00LogY ^ 2) 1 5 = q11EdgeS005G022082P00LogH1 := by
  have hBridge1 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge8 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogH1 = N3.frac (2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687) (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165) := by simp only [q11EdgeS005G022082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P00LogH2 = N3.frac (34164181721807167113717894635765893637428168020637880661072010495136) (168407945349015593496324298210780101971013266443955024022032250492055) := by simp only [q11EdgeS005G022082P00LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (168407945349015593496324298210780101971013266443955024022032250492055 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2445471128778498727943423329549479369450020478658690732988421677880508067068951593535056055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286806574913959932129 : Int) * (34164181721807167113717894635765893637428168020637880661072010495136 : Int) * (2445471128778498727943423329549479369450020478658690732988421677880508067068951593535056055 : Int) = (9798511944369627896236598577456361626356540365892393225277924177681776188580074244624544 : Int) * 14521114925488837144801 * 168407945349015593496324298210780101971013266443955024022032250492055 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH2) = N3.frac (9798511944369627896236598577456361626356540365892393225277924177681776188580074244624544) (2445471128778498727943423329549479369450020478658690732988421677880508067068951593535056055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2445471128778498727943423329549479369450020478658690732988421677880508067068951593535056055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2445471128778498727943423329549479369450020478658690732988421677880508067068951593535056055 + (9798511944369627896236598577456361626356540365892393225277924177681776188580074244624544 : Int) * 3) * (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 : Int) = (2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687 : Int) * 3 * 2445471128778498727943423329549479369450020478658690732988421677880508067068951593535056055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH2)) = N3.frac (2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687) (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687 : Int) * 7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 = (2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687 : Int) * 7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH2)) = q11EdgeS005G022082P00LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 1 4 q11EdgeS005G022082P00LogH2 q11EdgeS005G022082P00LogH1 q11EdgeS005G022082P00LogH2_exact hBridge32
theorem q11EdgeS005G022082P00LogH0_exact : hsum (q11EdgeS005G022082P00LogY ^ 2) 0 6 = q11EdgeS005G022082P00LogH0 := by
  have hBridge1 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge6 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge8 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G022082P00LogH0 = N3.frac (35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596) (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055) := by simp only [q11EdgeS005G022082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G022082P00LogH1 = N3.frac (2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687) (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165) := by simp only [q11EdgeS005G022082P00LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (286806574913959932129 : Int) * (2474866664611607611632133125281848454329090099756367912664255450413553395634691816268929687 : Int) * (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) = (236602677148663729513761382948961307223804222454240286506140724962704814530780700608643201150115017580664404541 : Int) * 14521114925488837144801 * 7336413386335496183830269988648438108350061435976072198965265033641524201206854780605168165 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH1) = N3.frac (236602677148663729513761382948961307223804222454240286506140724962704814530780700608643201150115017580664404541) (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 + (236602677148663729513761382948961307223804222454240286506140724962704814530780700608643201150115017580664404541 : Int) * 1) * (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) = (35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596 : Int) * 1 * 35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH1)) = N3.frac (35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596) (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596 : Int) * 35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 = (35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596 : Int) * 35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G022082P00LogY ^ 2) * q11EdgeS005G022082P00LogH1)) = q11EdgeS005G022082P00LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 0 5 q11EdgeS005G022082P00LogH1 q11EdgeS005G022082P00LogH0 q11EdgeS005G022082P00LogH1_exact hBridge32
theorem q11EdgeS005G022082P00LogP0_exact : (q11EdgeS005G022082P00LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P00LogP0 := by
  have hBridge1 : q11EdgeS005G022082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P00LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G022082P00LogP1_exact : (q11EdgeS005G022082P00LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P00LogP1 := by
  have hBridge1 : q11EdgeS005G022082P00LogP1 = N3.frac (286806574913959932129) (14521114925488837144801) := by simp only [q11EdgeS005G022082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P00LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P00LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge10 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (286806574913959932129 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 1 * 14521114925488837144801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogP0 * (q11EdgeS005G022082P00LogY ^ 2)) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (286806574913959932129 : Int) * 14521114925488837144801 = (286806574913959932129 : Int) * 14521114925488837144801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P00LogP0 * (q11EdgeS005G022082P00LogY ^ 2)) = q11EdgeS005G022082P00LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 0 q11EdgeS005G022082P00LogP0 q11EdgeS005G022082P00LogP1 q11EdgeS005G022082P00LogP0_exact hBridge19
theorem q11EdgeS005G022082P00LogP2_exact : (q11EdgeS005G022082P00LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P00LogP2 := by
  have hBridge1 : q11EdgeS005G022082P00LogP2 = N3.frac (82258011413876910649704789629246286472641) (210862778679254676343767336263987193841329601) := by simp only [q11EdgeS005G022082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P00LogP1 = N3.frac (286806574913959932129) (14521114925488837144801) := by simp only [q11EdgeS005G022082P00LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge10 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge9.trans hBridge8
  have hInt11 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (210862778679254676343767336263987193841329601 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (286806574913959932129 : Int) * (286806574913959932129 : Int) * (210862778679254676343767336263987193841329601 : Int) = (82258011413876910649704789629246286472641 : Int) * 14521114925488837144801 * 14521114925488837144801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogP1 * (q11EdgeS005G022082P00LogY ^ 2)) = N3.frac (82258011413876910649704789629246286472641) (210862778679254676343767336263987193841329601) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (210862778679254676343767336263987193841329601 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (210862778679254676343767336263987193841329601 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (82258011413876910649704789629246286472641 : Int) * 210862778679254676343767336263987193841329601 = (82258011413876910649704789629246286472641 : Int) * 210862778679254676343767336263987193841329601 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P00LogP1 * (q11EdgeS005G022082P00LogY ^ 2)) = q11EdgeS005G022082P00LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 1 q11EdgeS005G022082P00LogP1 q11EdgeS005G022082P00LogP2 q11EdgeS005G022082P00LogP1_exact hBridge19
theorem q11EdgeS005G022082P00LogP3_exact : (q11EdgeS005G022082P00LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P00LogP3 := by
  have hBridge1 : q11EdgeS005G022082P00LogP3 = N3.frac (23592138512847459330039393411119244448872868999894259175382689) (3061962642709374427205896331105092763109332117162818618582404554401) := by simp only [q11EdgeS005G022082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P00LogP2 = N3.frac (82258011413876910649704789629246286472641) (210862778679254676343767336263987193841329601) := by simp only [q11EdgeS005G022082P00LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge10 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge9.trans hBridge8
  have hInt11 : (210862778679254676343767336263987193841329601 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (3061962642709374427205896331105092763109332117162818618582404554401 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (82258011413876910649704789629246286472641 : Int) * (286806574913959932129 : Int) * (3061962642709374427205896331105092763109332117162818618582404554401 : Int) = (23592138512847459330039393411119244448872868999894259175382689 : Int) * 210862778679254676343767336263987193841329601 * 14521114925488837144801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogP2 * (q11EdgeS005G022082P00LogY ^ 2)) = N3.frac (23592138512847459330039393411119244448872868999894259175382689) (3061962642709374427205896331105092763109332117162818618582404554401) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (3061962642709374427205896331105092763109332117162818618582404554401 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (3061962642709374427205896331105092763109332117162818618582404554401 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (23592138512847459330039393411119244448872868999894259175382689 : Int) * 3061962642709374427205896331105092763109332117162818618582404554401 = (23592138512847459330039393411119244448872868999894259175382689 : Int) * 3061962642709374427205896331105092763109332117162818618582404554401 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P00LogP2 * (q11EdgeS005G022082P00LogY ^ 2)) = q11EdgeS005G022082P00LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 2 q11EdgeS005G022082P00LogP2 q11EdgeS005G022082P00LogP3 q11EdgeS005G022082P00LogP2_exact hBridge19
theorem q11EdgeS005G022082P00LogP4_exact : (q11EdgeS005G022082P00LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P00LogP4 := by
  have hBridge1 : q11EdgeS005G022082P00LogP4 = N3.frac (6766380441765504109032964633094175818772620169828086198052439395106983946041514881) (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201) := by simp only [q11EdgeS005G022082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P00LogP3 = N3.frac (23592138512847459330039393411119244448872868999894259175382689) (3061962642709374427205896331105092763109332117162818618582404554401) := by simp only [q11EdgeS005G022082P00LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge10 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge9.trans hBridge8
  have hInt11 : (3061962642709374427205896331105092763109332117162818618582404554401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (23592138512847459330039393411119244448872868999894259175382689 : Int) * (286806574913959932129 : Int) * (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 : Int) = (6766380441765504109032964633094175818772620169828086198052439395106983946041514881 : Int) * 3061962642709374427205896331105092763109332117162818618582404554401 * 14521114925488837144801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogP3 * (q11EdgeS005G022082P00LogY ^ 2)) = N3.frac (6766380441765504109032964633094175818772620169828086198052439395106983946041514881) (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6766380441765504109032964633094175818772620169828086198052439395106983946041514881 : Int) * 44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 = (6766380441765504109032964633094175818772620169828086198052439395106983946041514881 : Int) * 44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P00LogP3 * (q11EdgeS005G022082P00LogY ^ 2)) = q11EdgeS005G022082P00LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 3 q11EdgeS005G022082P00LogP3 q11EdgeS005G022082P00LogP4 q11EdgeS005G022082P00LogP3_exact hBridge19
theorem q11EdgeS005G022082P00LogP5_exact : (q11EdgeS005G022082P00LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P00LogP5 := by
  have hBridge1 : q11EdgeS005G022082P00LogP5 = N3.frac (1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649) (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001) := by simp only [q11EdgeS005G022082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P00LogP4 = N3.frac (6766380441765504109032964633094175818772620169828086198052439395106983946041514881) (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201) := by simp only [q11EdgeS005G022082P00LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge10 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge9.trans hBridge8
  have hInt11 : (44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6766380441765504109032964633094175818772620169828086198052439395106983946041514881 : Int) * (286806574913959932129 : Int) * (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 : Int) = (1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649 : Int) * 44463111432336340508062242355445079444545826884703467872516757779645601219435483518819201 * 14521114925488837144801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogP4 * (q11EdgeS005G022082P00LogY ^ 2)) = N3.frac (1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649) (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649 : Int) * 645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 = (1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649 : Int) * 645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P00LogP4 * (q11EdgeS005G022082P00LogY ^ 2)) = q11EdgeS005G022082P00LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 4 q11EdgeS005G022082P00LogP4 q11EdgeS005G022082P00LogP5 q11EdgeS005G022082P00LogP4_exact hBridge19
theorem q11EdgeS005G022082P00LogP6_exact : (q11EdgeS005G022082P00LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P00LogP6 := by
  have hBridge1 : q11EdgeS005G022082P00LogP6 = N3.frac (556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721) (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801) := by simp only [q11EdgeS005G022082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G022082P00LogP5 = N3.frac (1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649) (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001) := by simp only [q11EdgeS005G022082P00LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge8 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge10 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge9.trans hBridge8
  have hInt11 : (645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1940642399067571354209660211906146557822230394502308505939679730423235590572032606807623232855103511649 : Int) * (286806574913959932129 : Int) * (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 : Int) = (556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721 : Int) * 645653951053772582213056708495294762414234578233170178549379156562965926809170459813484903650041395767776124001 * 14521114925488837144801 := by decide +kernel
  have hBridge15 : (q11EdgeS005G022082P00LogP5 * (q11EdgeS005G022082P00LogY ^ 2)) = N3.frac (556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721) (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721 : Int) * 9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 = (556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721 : Int) * 9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G022082P00LogP5 * (q11EdgeS005G022082P00LogY ^ 2)) = q11EdgeS005G022082P00LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00LogY ^ 2) 5 q11EdgeS005G022082P00LogP5 q11EdgeS005G022082P00LogP6 q11EdgeS005G022082P00LogP5_exact hBridge19
def q11EdgeS005G022082P00LogPositive : QI := ⟨((-38888252513 : Rat) / 137438953472), ((-311106020065 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P00LogPositive_exact : logPos q11EdgeS005G022082P00LogArgument q11EdgeS005G022082P00LogK = q11EdgeS005G022082P00LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G022082P00LogArgument q11EdgeS005G022082P00LogK q11EdgeS005G022082P00LogDown q11EdgeS005G022082P00LogUp q11EdgeS005G022082P00LogY q11EdgeS005G022082P00LogH0 q11EdgeS005G022082P00LogP6 q11EdgeS005G022082P00LogPositive
    q11EdgeS005G022082P00LogDown_exact q11EdgeS005G022082P00LogUp_exact q11EdgeS005G022082P00LogY_exact q11EdgeS005G022082P00LogH0_exact q11EdgeS005G022082P00LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P00LogDown = N3.frac (51784112113) (68719476736) := by simp only [q11EdgeS005G022082P00LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P00LogUp = N3.frac (828545793809) (1099511627776) := by simp only [q11EdgeS005G022082P00LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P00LogY = N3.frac (-16935364623) (120503588849) := by simp only [q11EdgeS005G022082P00LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G022082P00LogH0 = N3.frac (35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596) (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055) := by simp only [q11EdgeS005G022082P00LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G022082P00LogP6 = N3.frac (556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721) (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801) := by simp only [q11EdgeS005G022082P00LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (68719476736 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 68719476736 < (51784112113 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G022082P00LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (120503588849 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-16935364623 : Int) * 1 < (0 : Int) * 120503588849 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P00LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G022082P00LogY) = N3.frac (16935364623) (120503588849) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-16935364623) (120503588849))
  have hInt18 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-16935364623 : Int) * (35747569985106155751231880350190173240006706025278600106721994335925830789035155990350312901902391784808351224596 : Int) * (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 : Int) = (-605398132083983427008940375152379511211050857503264147966343687372644692696510157062265218495858235231529180163981825867308 : Int) * 120503588849 * 35510967307957492021718118967241211932782901802824359820215853610963125974504375289741669700752276767227686820055 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0) = N3.frac (-605398132083983427008940375152379511211050857503264147966343687372644692696510157062265218495858235231529180163981825867308) (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-605398132083983427008940375152379511211050857503264147966343687372644692696510157062265218495858235231529180163981825867308 : Int) * (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 : Int) = (-1210796264167966854017880750304759022422101715006528295932687374745289385393020314124530436991716470463058360327963651734616 : Int) * 1 * 4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) = N3.frac (-1210796264167966854017880750304759022422101715006528295932687374745289385393020314124530436991716470463058360327963651734616) (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1129795282321732900829742807585860227317000174677254980108098093512080124553110517816898806061401487414388958862891512602644894511638822388000049 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (16935364623 : Int) * (556588999609380329939870370859241569500780266191008203086348970962380849512448788978575650101446749851472748923989600870721 : Int) * (1129795282321732900829742807585860227317000174677254980108098093512080124553110517816898806061401487414388958862891512602644894511638822388000049 : Int) = (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183 : Int) * 120503588849 * 9375615225347776155092418093911006746011209619034231690661653893163214104940524615104351978613339360249288527502148340623027368468801 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) = N3.frac (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183) (1129795282321732900829742807585860227317000174677254980108098093512080124553110517816898806061401487414388958862891512602644894511638822388000049) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (120503588849 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-16935364623 : Int) * (-16935364623 : Int) * (14521114925488837144801 : Int) = (286806574913959932129 : Int) * 120503588849 * 120503588849 := by decide +kernel
  have hBridge37 : (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) = N3.frac (286806574913959932129) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G022082P00LogY ^ 2) = (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogY) := pow_two q11EdgeS005G022082P00LogY
  have hBridge39 : (q11EdgeS005G022082P00LogY ^ 2) = N3.frac (286806574913959932129) (14521114925488837144801) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 14521114925488837144801 - (286806574913959932129 : Int) * 1) * (14521114925488837144801 : Int) = (14234308350574877212672 : Int) * 1 * 14521114925488837144801 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2)) = N3.frac (14234308350574877212672) (14521114925488837144801) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (1129795282321732900829742807585860227317000174677254980108098093512080124553110517816898806061401487414388958862891512602644894511638822388000049 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (14521114925488837144801 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (1107480693053668251966336891929739226733174994513209229822788969798940200926031355993920748208300305083158116752838366177700634448788181670166528 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (14234308350574877212672 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183 : Int) * 14521114925488837144801 * (1107480693053668251966336891929739226733174994513209229822788969798940200926031355993920748208300305083158116752838366177700634448788181670166528 : Int) = (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183 : Int) * 1129795282321732900829742807585860227317000174677254980108098093512080124553110517816898806061401487414388958862891512602644894511638822388000049 * (14234308350574877212672 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))) = N3.frac (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183) (1107480693053668251966336891929739226733174994513209229822788969798940200926031355993920748208300305083158116752838366177700634448788181670166528) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1107480693053668251966336891929739226733174994513209229822788969798940200926031355993920748208300305083158116752838366177700634448788181670166528 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183 : Int) * (553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 : Int) = (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183 : Int) * 1 * 1107480693053668251966336891929739226733174994513209229822788969798940200926031355993920748208300305083158116752838366177700634448788181670166528 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2)))) = N3.frac (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183) (553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G022082P00LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P00LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G022082P00LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G022082P00LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((828545793809 : Int) * 68719476736 - (51784112113 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 68719476736 := by decide +kernel
  have hBridge71 : (q11EdgeS005G022082P00LogUp - q11EdgeS005G022082P00LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (828545793808 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (51784112113 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 68719476736 * (828545793808 : Int) = (1 : Int) * 1099511627776 * (51784112113 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P00LogUp - q11EdgeS005G022082P00LogDown) / q11EdgeS005G022082P00LogDown) = N3.frac (1) (828545793808) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-1210796264167966854017880750304759022422101715006528295932687374745289385393020314124530436991716470463058360327963651734616 : Int) * 553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 - (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183 : Int) * 4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695) * (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) = (-8617423687463909858008712519041056365464273712287101749740598199241691004835868828097316685307044213262881755793592192167845654508587705062802041 : Int) * 4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 * 553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) = N3.frac (-8617423687463909858008712519041056365464273712287101749740598199241691004835868828097316685307044213262881755793592192167845654508587705062802041) (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G022082P00LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-8617423687463909858008712519041056365464273712287101749740598199241691004835868828097316685307044213262881755793592192167845654508587705062802041 : Int) * 1 + (0 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) * (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) = (-8617423687463909858008712519041056365464273712287101749740598199241691004835868828097316685307044213262881755793592192167845654508587705062802041 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) + ((q11EdgeS005G022082P00LogK : Rat) * L2.lo)) = N3.frac (-8617423687463909858008712519041056365464273712287101749740598199241691004835868828097316685307044213262881755793592192167845654508587705062802041) (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-1210796264167966854017880750304759022422101715006528295932687374745289385393020314124530436991716470463058360327963651734616 : Int) * 553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 + (9426037653535660458615748395855489788734509890947723283251353777068758902685812018966962369657267648552962096575894802605898419903183 : Int) * 4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695) * (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) = (-8617423686427045716119789868593324041920169835526305661736348638084042089358305348801877363220678352600582314452766361544497226221938878873451911 : Int) * 4279199004108389984554317986602103502556543423224687522736926781967072531331467696466625413042213225558660050133243967566695 * 553740346526834125983168445964869613366587497256604614911394484899470100463015677996960374104150152541579058376419183088850317224394090835083264 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) = N3.frac (-8617423686427045716119789868593324041920169835526305661736348638084042089358305348801877363220678352600582314452766361544497226221938878873451911) (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (828545793808 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-8617423686427045716119789868593324041920169835526305661736348638084042089358305348801877363220678352600582314452766361544497226221938878873451911 : Int) * 828545793808 + (1 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) * (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) = (-8617423686390287676568347259347574560144088634109730848949240798544093375478115150660020185036669130791584719110300129054689219655762399425838471 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 * 828545793808 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) + ((q11EdgeS005G022082P00LogUp - q11EdgeS005G022082P00LogDown) / q11EdgeS005G022082P00LogDown)) = N3.frac (-8617423686390287676568347259347574560144088634109730848949240798544093375478115150660020185036669130791584719110300129054689219655762399425838471) (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G022082P00LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-8617423686390287676568347259347574560144088634109730848949240798544093375478115150660020185036669130791584719110300129054689219655762399425838471 : Int) * 1 + (0 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) * (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Int) = (-8617423686390287676568347259347574560144088634109730848949240798544093375478115150660020185036669130791584719110300129054689219655762399425838471 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) + ((q11EdgeS005G022082P00LogUp - q11EdgeS005G022082P00LogDown) / q11EdgeS005G022082P00LogDown)) + ((q11EdgeS005G022082P00LogK : Rat) * L2.hi)) = N3.frac (-8617423686390287676568347259347574560144088634109730848949240798544093375478115150660020185036669130791584719110300129054689219655762399425838471) (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Nat) := by decide +kernel
  have hInt114 : (-311106020104 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 ≤ (-8617423687463909858008712519041056365464273712287101749740598199241691004835868828097316685307044213262881755793592192167845654508587705062802041 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-8617423687463909858008712519041056365464273712287101749740598199241691004835868828097316685307044213262881755793592192167845654508587705062802041 : Int) * 1099511627776 < ((-311106020104 : Int)+1) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) + ((q11EdgeS005G022082P00LogK : Rat) * L2.lo))) = N3.frac (-311106020104) 1099511627776 := root129_rdn_cert (-311106020104 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 : Nat) := by decide +kernel
  have hInt118 : ((-311106020065 : Int)-1) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 < (-8617423686390287676568347259347574560144088634109730848949240798544093375478115150660020185036669130791584719110300129054689219655762399425838471 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-8617423686390287676568347259347574560144088634109730848949240798544093375478115150660020185036669130791584719110300129054689219655762399425838471 : Int) * 1099511627776 ≤ (-311106020065 : Int) * 30455719058975876929074264528067828735162312349113253820126696669470855525465862289832820575728258389786848210703055069886767447341674995929579520 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) + ((q11EdgeS005G022082P00LogUp - q11EdgeS005G022082P00LogDown) / q11EdgeS005G022082P00LogDown)) + ((q11EdgeS005G022082P00LogK : Rat) * L2.hi))) = N3.frac (-311106020065) 1099511627776 := root129_rup_cert (-311106020065 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G022082P00LogPositive.lo = N3.frac (-38888252513) (137438953472) := by simp only [q11EdgeS005G022082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G022082P00LogPositive.hi = N3.frac (-311106020065) (1099511627776) := by simp only [q11EdgeS005G022082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-311106020104 : Int) * 137438953472 = (-38888252513 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) - ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) + ((q11EdgeS005G022082P00LogK : Rat) * L2.lo))) = q11EdgeS005G022082P00LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-311106020065 : Int) * 1099511627776 = (-311106020065 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G022082P00LogY * q11EdgeS005G022082P00LogH0)) + ((2 : Rat) * (((-q11EdgeS005G022082P00LogY) * q11EdgeS005G022082P00LogP6) / ((1 : Rat) - (q11EdgeS005G022082P00LogY ^ 2))))) + ((q11EdgeS005G022082P00LogUp - q11EdgeS005G022082P00LogDown) / q11EdgeS005G022082P00LogDown)) + ((q11EdgeS005G022082P00LogK : Rat) * L2.hi))) = q11EdgeS005G022082P00LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G022082P00LogValue : QI := ⟨((-38888252513 : Rat) / 137438953472), ((-311106020065 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G022082P00LogValue_exact : logI q11EdgeS005G022082P00LogArgument = q11EdgeS005G022082P00LogValue := by
  refine q11LogI082_exact q11EdgeS005G022082P00LogArgument q11EdgeS005G022082P00LogK q11EdgeS005G022082P00LogPositive q11EdgeS005G022082P00LogValue q11EdgeS005G022082P00LogK_exact q11EdgeS005G022082P00LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P00LogArgument = N3.frac (2447093329183287561516696049574892846329361) (3247385467158337676087497696522134025000000) := by simp only [q11EdgeS005G022082P00LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (3247385467158337676087497696522134025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 3247385467158337676087497696522134025000000 < (2447093329183287561516696049574892846329361 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G022082P00LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P00LogPositive.lo = N3.frac (-38888252513) (137438953472) := by simp only [q11EdgeS005G022082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G022082P00LogPositive.hi = N3.frac (-311106020065) (1099511627776) := by simp only [q11EdgeS005G022082P00LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G022082P00LogValue.lo = N3.frac (-38888252513) (137438953472) := by simp only [q11EdgeS005G022082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G022082P00LogValue.hi = N3.frac (-311106020065) (1099511627776) := by simp only [q11EdgeS005G022082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-38888252513 : Int) * 137438953472 = (-38888252513 : Int) * 137438953472 := by decide +kernel
  have hBridge16 : q11EdgeS005G022082P00LogPositive.lo = q11EdgeS005G022082P00LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-311106020065 : Int) * 1099511627776 = (-311106020065 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G022082P00LogPositive.hi = q11EdgeS005G022082P00LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G022082P00AtanMagnitude : Rat := ((25918983190697866077 : Rat) / 520795031762500000000)
def q11EdgeS005G022082P00AtanReduced : Rat := ((25918983190697866077 : Rat) / 520795031762500000000)
def q11EdgeS005G022082P00AtanRatio : Rat := ((25918983190697866077 : Rat) / 520795031762500000000)
def q11EdgeS005G022082P00AtanDown : Rat := ((1710019157 : Rat) / 34359738368)
def q11EdgeS005G022082P00AtanUp : Rat := ((54720613025 : Rat) / 1099511627776)
def q11EdgeS005G022082P00AtanIndex : Nat := 0
theorem q11EdgeS005G022082P00AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G022082P00AtanArgument = q11EdgeS005G022082P00AtanMagnitude := by
  have hBridge1 : q11EdgeS005G022082P00AtanArgument = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 520795031762500000000 ≤ (25918983190697866077 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G022082P00AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P00AtanMagnitude = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25918983190697866077 : Int) * 520795031762500000000 = (25918983190697866077 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P00AtanArgument = q11EdgeS005G022082P00AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P00AtanReduced_exact : q11AtanPArg082 q11EdgeS005G022082P00AtanMagnitude = q11EdgeS005G022082P00AtanReduced := by
  have hBridge1 : q11EdgeS005G022082P00AtanMagnitude = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (25918983190697866077 : Int) * 1 ≤ (1 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G022082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G022082P00AtanReduced = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (25918983190697866077 : Int) * 520795031762500000000 = (25918983190697866077 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G022082P00AtanMagnitude = q11EdgeS005G022082P00AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G022082P00AtanIndex_exact : atIdx q11EdgeS005G022082P00AtanReduced = q11EdgeS005G022082P00AtanIndex := by
  have hBridge1 : q11EdgeS005G022082P00AtanReduced = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt11 : 0 < (8 : Int) := by decide +kernel
  have hInt12 : (25918983190697866077 : Int) * 8 < (1 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge13 : q11EdgeS005G022082P00AtanReduced < ((1 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge9] using N3.lt hInt10 hInt11 hInt12
  simp only [atIdx, if_pos hBridge13, q11EdgeS005G022082P00AtanIndex]
theorem q11EdgeS005G022082P00AtanRatio_exact : (q11EdgeS005G022082P00AtanReduced - (q11EdgeS005G022082P00AtanIndex : Rat) / 4) / (1 + q11EdgeS005G022082P00AtanReduced * ((q11EdgeS005G022082P00AtanIndex : Rat) / 4)) = q11EdgeS005G022082P00AtanRatio := by
  have hBridge1 : q11EdgeS005G022082P00AtanReduced = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge3 : (q11EdgeS005G022082P00AtanIndex : Rat) = (0 : Rat) := by simp only [q11EdgeS005G022082P00AtanIndex, Nat.cast_zero]
  have hBridge4 : (q11EdgeS005G022082P00AtanIndex : Rat) = N3.frac (0) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (0 : Int) * 1 * (1 : Int) = (0 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat)) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((25918983190697866077 : Int) * 1 - (0 : Int) * 520795031762500000000) * (520795031762500000000 : Int) = (25918983190697866077 : Int) * 520795031762500000000 * 1 := by decide +kernel
  have hBridge16 : (q11EdgeS005G022082P00AtanReduced - ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (25918983190697866077) (520795031762500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (25918983190697866077 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 520795031762500000000 * 1 := by decide +kernel
  have hBridge22 : (q11EdgeS005G022082P00AtanReduced * ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat))) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 1 + (0 : Int) * 1) * (1 : Int) = (1 : Int) * 1 * 1 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G022082P00AtanReduced * ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat)))) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (25918983190697866077 : Int) * 1 * (520795031762500000000 : Int) = (25918983190697866077 : Int) * 520795031762500000000 * (1 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G022082P00AtanReduced - ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P00AtanReduced * ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat))))) = N3.frac (25918983190697866077) (520795031762500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G022082P00AtanRatio = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (520795031762500000000 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (25918983190697866077 : Int) * 520795031762500000000 = (25918983190697866077 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G022082P00AtanReduced - ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G022082P00AtanReduced * ((q11EdgeS005G022082P00AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G022082P00AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G022082P00AtanDown_exact : rdn q11EdgeS005G022082P00AtanRatio = q11EdgeS005G022082P00AtanDown := by
  have hBridge1 : q11EdgeS005G022082P00AtanRatio = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (520795031762500000000 : Nat) := by decide +kernel
  have hInt3 : (54720613024 : Int) * 520795031762500000000 ≤ (25918983190697866077 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (25918983190697866077 : Int) * 1099511627776 < ((54720613024 : Int)+1) * 520795031762500000000 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G022082P00AtanRatio) = N3.frac (54720613024) 1099511627776 := root129_rdn_cert (54720613024 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (54720613024 : Int) * 34359738368 = (1710019157 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G022082P00AtanRatio) = q11EdgeS005G022082P00AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G022082P00AtanUp_exact : rup q11EdgeS005G022082P00AtanRatio = q11EdgeS005G022082P00AtanUp := by
  have hBridge1 : q11EdgeS005G022082P00AtanRatio = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (520795031762500000000 : Nat) := by decide +kernel
  have hInt3 : ((54720613025 : Int)-1) * 520795031762500000000 < (25918983190697866077 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (25918983190697866077 : Int) * 1099511627776 ≤ (54720613025 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G022082P00AtanRatio) = N3.frac (54720613025) 1099511627776 := root129_rup_cert (54720613025 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G022082P00AtanUp = N3.frac (54720613025) (1099511627776) := by simp only [q11EdgeS005G022082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (54720613025 : Int) * 1099511627776 = (54720613025 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G022082P00AtanRatio) = q11EdgeS005G022082P00AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G022082P00AtanH0 : Rat := ((103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161 : Rat) / (45 * 2 ^ 350))
def q11EdgeS005G022082P00AtanH1 : Rat := ((29096804302622158755217673275763372958666295270077788445836285430475467769055117404231 : Rat) / (45 * 2 ^ 280))
def q11EdgeS005G022082P00AtanH2 : Rat := ((14783390511898627907452724600983049314760544506197672976440378241 : Rat) / (45 * 2 ^ 210))
def q11EdgeS005G022082P00AtanH3 : Rat := ((12520052429464963729671730106861094325411085 : Rat) / (63 * 2 ^ 140))
def q11EdgeS005G022082P00AtanH4 : Rat := ((1178199121657796492893 : Rat) / (9 * 2 ^ 70))
def q11EdgeS005G022082P00AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G022082P00AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G022082P00AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G022082P00AtanP1 : Rat := ((2924165517306990649 : Rat) / (1 * 2 ^ 70))
def q11EdgeS005G022082P00AtanP2 : Rat := ((8550743972607260228788744324573441201 : Rat) / (1 * 2 ^ 140))
def q11EdgeS005G022082P00AtanP3 : Rat := ((25003790672018741386453117871394857598087133279458329449 : Rat) / (1 * 2 ^ 210))
def q11EdgeS005G022082P00AtanP4 : Rat := ((73115222485079390265870157775059685742864846166474521617201821059004322401 : Rat) / (1 * 2 ^ 280))
def q11EdgeS005G022082P00AtanP5 : Rat := ((213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249 : Rat) / (1 * 2 ^ 350))
def q11EdgeS005G022082P00AtanP6 : Rat := ((625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601 : Rat) / (1 * 2 ^ 420))
theorem q11EdgeS005G022082P00AtanH6_exact : hsum (-q11EdgeS005G022082P00AtanDown ^ 2) 6 0 = q11EdgeS005G022082P00AtanH6 := by
  have hBridge1 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge8 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (-2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G022082P00AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G022082P00AtanH5_exact : hsum (-q11EdgeS005G022082P00AtanDown ^ 2) 5 1 = q11EdgeS005G022082P00AtanH5 := by
  have hBridge1 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge8 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (-2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P00AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G022082P00AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-2924165517306990649 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH6)) = q11EdgeS005G022082P00AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P00AtanDown ^ 2) 5 0 q11EdgeS005G022082P00AtanH6 q11EdgeS005G022082P00AtanH5 q11EdgeS005G022082P00AtanH6_exact hBridge33
private theorem root158SharedFracBridge_373fc5152574904c : q11EdgeS005G022082P00AtanH4 = N3.frac (1178199121657796492893) (((9 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanH4_exact : hsum (-q11EdgeS005G022082P00AtanDown ^ 2) 4 2 = q11EdgeS005G022082P00AtanH4 := by
  have hBridge1 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge8 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (-2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P00AtanH4 = N3.frac (1178199121657796492893) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_373fc5152574904c
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P00AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G022082P00AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt23 : (-2924165517306990649 : Int) * (1 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (-265833228846090059 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH5) = N3.frac (-265833228846090059) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt27 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt28 : ((1 : Int) * ((1 * 2 ^ 70 : Nat) : Int) + (-265833228846090059 : Int) * 9) * (((9 * 2 ^ 70 : Nat) : Int) : Int) = (1178199121657796492893 : Int) * 9 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH5)) = N3.frac (1178199121657796492893) (((9 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt31 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt32 : (1178199121657796492893 : Int) * ((9 * 2 ^ 70 : Nat) : Int) = (1178199121657796492893 : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH5)) = q11EdgeS005G022082P00AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P00AtanDown ^ 2) 4 1 q11EdgeS005G022082P00AtanH5 q11EdgeS005G022082P00AtanH4 q11EdgeS005G022082P00AtanH5_exact hBridge33
private theorem root158SharedFracBridge_85a6a2f6ab014a47 : q11EdgeS005G022082P00AtanH3 = N3.frac (12520052429464963729671730106861094325411085) (((63 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanH3_exact : hsum (-q11EdgeS005G022082P00AtanDown ^ 2) 3 3 = q11EdgeS005G022082P00AtanH3 := by
  have hBridge1 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge8 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (-2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P00AtanH3 = N3.frac (12520052429464963729671730106861094325411085) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_85a6a2f6ab014a47
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P00AtanH4 = N3.frac (1178199121657796492893) (((9 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_373fc5152574904c
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((9 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt22 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2924165517306990649 : Int) * (1178199121657796492893 : Int) * (((9 * 2 ^ 140 : Nat) : Int) : Int) = (-3445249244073112491730203071944145957557 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((9 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH4) = N3.frac (-3445249244073112491730203071944145957557) (((9 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 140 : Nat) : Int) + (-3445249244073112491730203071944145957557 : Int) * 7) * (((63 * 2 ^ 140 : Nat) : Int) : Int) = (12520052429464963729671730106861094325411085 : Int) * 7 * ((9 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH4)) = N3.frac (12520052429464963729671730106861094325411085) (((63 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt31 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt32 : (12520052429464963729671730106861094325411085 : Int) * ((63 * 2 ^ 140 : Nat) : Int) = (12520052429464963729671730106861094325411085 : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH4)) = q11EdgeS005G022082P00AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P00AtanDown ^ 2) 3 2 q11EdgeS005G022082P00AtanH4 q11EdgeS005G022082P00AtanH3 q11EdgeS005G022082P00AtanH4_exact hBridge33
private theorem root158SharedFracBridge_cfef3e3a2d12da60 : q11EdgeS005G022082P00AtanH2 = N3.frac (14783390511898627907452724600983049314760544506197672976440378241) (((45 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanH2_exact : hsum (-q11EdgeS005G022082P00AtanDown ^ 2) 2 4 = q11EdgeS005G022082P00AtanH2 := by
  have hBridge1 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge8 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (-2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P00AtanH2 = N3.frac (14783390511898627907452724600983049314760544506197672976440378241) (((45 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cfef3e3a2d12da60
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P00AtanH3 = N3.frac (12520052429464963729671730106861094325411085) (((63 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_85a6a2f6ab014a47
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((63 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 63 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 62)
  have hInt22 : (((9 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt23 : (-2924165517306990649 : Int) * (12520052429464963729671730106861094325411085 : Int) * (((9 * 2 ^ 210 : Nat) : Int) : Int) = (-5230100798445294388399608406621046016815656900909158739420595 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((63 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH3) = N3.frac (-5230100798445294388399608406621046016815656900909158739420595) (((9 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((9 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 9 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 8)
  have hInt27 : (((45 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((9 * 2 ^ 210 : Nat) : Int) + (-5230100798445294388399608406621046016815656900909158739420595 : Int) * 5) * (((45 * 2 ^ 210 : Nat) : Int) : Int) = (14783390511898627907452724600983049314760544506197672976440378241 : Int) * 5 * ((9 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH3)) = N3.frac (14783390511898627907452724600983049314760544506197672976440378241) (((45 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (14783390511898627907452724600983049314760544506197672976440378241 : Int) * ((45 * 2 ^ 210 : Nat) : Int) = (14783390511898627907452724600983049314760544506197672976440378241 : Int) * ((45 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH3)) = q11EdgeS005G022082P00AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P00AtanDown ^ 2) 2 3 q11EdgeS005G022082P00AtanH3 q11EdgeS005G022082P00AtanH2 q11EdgeS005G022082P00AtanH3_exact hBridge33
private theorem root158SharedFracBridge_1d4648d9c151ae5b : q11EdgeS005G022082P00AtanH1 = N3.frac (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231) (((45 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanH1_exact : hsum (-q11EdgeS005G022082P00AtanDown ^ 2) 1 5 = q11EdgeS005G022082P00AtanH1 := by
  have hBridge1 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge8 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (-2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P00AtanH1 = N3.frac (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231) (((45 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1d4648d9c151ae5b
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P00AtanH2 = N3.frac (14783390511898627907452724600983049314760544506197672976440378241) (((45 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_cfef3e3a2d12da60
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-2924165517306990649 : Int) * (14783390511898627907452724600983049314760544506197672976440378241 : Int) * (((45 * 2 ^ 280 : Nat) : Int) : Int) = (-43229080763777308574255326589410640969807315704304372940900715608096509023010068409 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((45 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH2) = N3.frac (-43229080763777308574255326589410640969807315704304372940900715608096509023010068409) (((45 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((45 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 280 : Nat) : Int) + (-43229080763777308574255326589410640969807315704304372940900715608096509023010068409 : Int) * 3) * (((45 * 2 ^ 280 : Nat) : Int) : Int) = (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231 : Int) * 3 * ((45 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH2)) = N3.frac (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231) (((45 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231 : Int) * ((45 * 2 ^ 280 : Nat) : Int) = (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231 : Int) * ((45 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH2)) = q11EdgeS005G022082P00AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P00AtanDown ^ 2) 1 4 q11EdgeS005G022082P00AtanH2 q11EdgeS005G022082P00AtanH1 q11EdgeS005G022082P00AtanH2_exact hBridge33
private theorem root158SharedFracBridge_f301d0c2a6e94068 : q11EdgeS005G022082P00AtanH0 = N3.frac (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161) (((45 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanH0_exact : hsum (-q11EdgeS005G022082P00AtanDown ^ 2) 0 6 = q11EdgeS005G022082P00AtanH0 := by
  have hBridge1 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge6 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge8 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (-2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G022082P00AtanH0 = N3.frac (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161) (((45 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f301d0c2a6e94068
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G022082P00AtanH1 = N3.frac (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231) (((45 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_1d4648d9c151ae5b
  have hInt20 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((45 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt22 : (((45 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt23 : (-2924165517306990649 : Int) * (29096804302622158755217673275763372958666295270077788445836285430475467769055117404231 : Int) * (((45 * 2 ^ 350 : Nat) : Int) : Int) = (-85083871805557396148795132940004992712538800773911687040322298638637846376766802214839652711123070035919 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((45 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH1) = N3.frac (-85083871805557396148795132940004992712538800773911687040322298638637846376766802214839652711123070035919) (((45 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((45 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt27 : (((45 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt28 : ((1 : Int) * ((45 * 2 ^ 350 : Nat) : Int) + (-85083871805557396148795132940004992712538800773911687040322298638637846376766802214839652711123070035919 : Int) * 1) * (((45 * 2 ^ 350 : Nat) : Int) : Int) = (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161 : Int) * 1 * ((45 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH1)) = N3.frac (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161) (((45 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((45 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt31 : (((45 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt32 : (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161 : Int) * ((45 * 2 ^ 350 : Nat) : Int) = (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161 : Int) * ((45 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G022082P00AtanDown ^ 2)) * q11EdgeS005G022082P00AtanH1)) = q11EdgeS005G022082P00AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G022082P00AtanDown ^ 2) 0 5 q11EdgeS005G022082P00AtanH1 q11EdgeS005G022082P00AtanH0 q11EdgeS005G022082P00AtanH1_exact hBridge33
theorem q11EdgeS005G022082P00AtanP0_exact : (q11EdgeS005G022082P00AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G022082P00AtanP0 := by
  have hBridge1 : q11EdgeS005G022082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G022082P00AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_963dec8bcbccb566 : q11EdgeS005G022082P00AtanP1 = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanP1_exact : (q11EdgeS005G022082P00AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G022082P00AtanP1 := by
  have hBridge1 : q11EdgeS005G022082P00AtanP1 = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_963dec8bcbccb566
  have hBridge2 : q11EdgeS005G022082P00AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G022082P00AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge10 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (2924165517306990649 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 1 * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P00AtanP0 * (q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (2924165517306990649 : Int) * ((1 * 2 ^ 70 : Nat) : Int) = (2924165517306990649 : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P00AtanP0 * (q11EdgeS005G022082P00AtanDown ^ 2)) = q11EdgeS005G022082P00AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00AtanDown ^ 2) 0 q11EdgeS005G022082P00AtanP0 q11EdgeS005G022082P00AtanP1 q11EdgeS005G022082P00AtanP0_exact hBridge19
private theorem root158SharedFracBridge_11eb2ccc5c339d0e : q11EdgeS005G022082P00AtanP2 = N3.frac (8550743972607260228788744324573441201) (((1 * 2 ^ 140 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanP2_exact : (q11EdgeS005G022082P00AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G022082P00AtanP2 := by
  have hBridge1 : q11EdgeS005G022082P00AtanP2 = N3.frac (8550743972607260228788744324573441201) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_11eb2ccc5c339d0e
  have hBridge2 : q11EdgeS005G022082P00AtanP1 = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := root158SharedFracBridge_963dec8bcbccb566
  have hBridge3 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge10 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (2924165517306990649 : Int) * (2924165517306990649 : Int) * (((1 * 2 ^ 140 : Nat) : Int) : Int) = (8550743972607260228788744324573441201 : Int) * ((1 * 2 ^ 70 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P00AtanP1 * (q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (8550743972607260228788744324573441201) (((1 * 2 ^ 140 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (8550743972607260228788744324573441201 : Int) * ((1 * 2 ^ 140 : Nat) : Int) = (8550743972607260228788744324573441201 : Int) * ((1 * 2 ^ 140 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P00AtanP1 * (q11EdgeS005G022082P00AtanDown ^ 2)) = q11EdgeS005G022082P00AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00AtanDown ^ 2) 1 q11EdgeS005G022082P00AtanP1 q11EdgeS005G022082P00AtanP2 q11EdgeS005G022082P00AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a19b58d5b3e592b7 : q11EdgeS005G022082P00AtanP3 = N3.frac (25003790672018741386453117871394857598087133279458329449) (((1 * 2 ^ 210 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanP3_exact : (q11EdgeS005G022082P00AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G022082P00AtanP3 := by
  have hBridge1 : q11EdgeS005G022082P00AtanP3 = N3.frac (25003790672018741386453117871394857598087133279458329449) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a19b58d5b3e592b7
  have hBridge2 : q11EdgeS005G022082P00AtanP2 = N3.frac (8550743972607260228788744324573441201) (((1 * 2 ^ 140 : Nat) : Int)) := root158SharedFracBridge_11eb2ccc5c339d0e
  have hBridge3 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge10 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 140 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 140 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (8550743972607260228788744324573441201 : Int) * (2924165517306990649 : Int) * (((1 * 2 ^ 210 : Nat) : Int) : Int) = (25003790672018741386453117871394857598087133279458329449 : Int) * ((1 * 2 ^ 140 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P00AtanP2 * (q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (25003790672018741386453117871394857598087133279458329449) (((1 * 2 ^ 210 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (25003790672018741386453117871394857598087133279458329449 : Int) * ((1 * 2 ^ 210 : Nat) : Int) = (25003790672018741386453117871394857598087133279458329449 : Int) * ((1 * 2 ^ 210 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P00AtanP2 * (q11EdgeS005G022082P00AtanDown ^ 2)) = q11EdgeS005G022082P00AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00AtanDown ^ 2) 2 q11EdgeS005G022082P00AtanP2 q11EdgeS005G022082P00AtanP3 q11EdgeS005G022082P00AtanP2_exact hBridge19
private theorem root158SharedFracBridge_370750a440f3a900 : q11EdgeS005G022082P00AtanP4 = N3.frac (73115222485079390265870157775059685742864846166474521617201821059004322401) (((1 * 2 ^ 280 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanP4_exact : (q11EdgeS005G022082P00AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G022082P00AtanP4 := by
  have hBridge1 : q11EdgeS005G022082P00AtanP4 = N3.frac (73115222485079390265870157775059685742864846166474521617201821059004322401) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_370750a440f3a900
  have hBridge2 : q11EdgeS005G022082P00AtanP3 = N3.frac (25003790672018741386453117871394857598087133279458329449) (((1 * 2 ^ 210 : Nat) : Int)) := root158SharedFracBridge_a19b58d5b3e592b7
  have hBridge3 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge10 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 210 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 210 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (25003790672018741386453117871394857598087133279458329449 : Int) * (2924165517306990649 : Int) * (((1 * 2 ^ 280 : Nat) : Int) : Int) = (73115222485079390265870157775059685742864846166474521617201821059004322401 : Int) * ((1 * 2 ^ 210 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P00AtanP3 * (q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (73115222485079390265870157775059685742864846166474521617201821059004322401) (((1 * 2 ^ 280 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (73115222485079390265870157775059685742864846166474521617201821059004322401 : Int) * ((1 * 2 ^ 280 : Nat) : Int) = (73115222485079390265870157775059685742864846166474521617201821059004322401 : Int) * ((1 * 2 ^ 280 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P00AtanP3 * (q11EdgeS005G022082P00AtanDown ^ 2)) = q11EdgeS005G022082P00AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00AtanDown ^ 2) 3 q11EdgeS005G022082P00AtanP3 q11EdgeS005G022082P00AtanP4 q11EdgeS005G022082P00AtanP3_exact hBridge19
private theorem root158SharedFracBridge_a98dcc5cce9bbbbb : q11EdgeS005G022082P00AtanP5 = N3.frac (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249) (((1 * 2 ^ 350 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanP5_exact : (q11EdgeS005G022082P00AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G022082P00AtanP5 := by
  have hBridge1 : q11EdgeS005G022082P00AtanP5 = N3.frac (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a98dcc5cce9bbbbb
  have hBridge2 : q11EdgeS005G022082P00AtanP4 = N3.frac (73115222485079390265870157775059685742864846166474521617201821059004322401) (((1 * 2 ^ 280 : Nat) : Int)) := root158SharedFracBridge_370750a440f3a900
  have hBridge3 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge10 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 280 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 280 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (73115222485079390265870157775059685742864846166474521617201821059004322401 : Int) * (2924165517306990649 : Int) * (((1 * 2 ^ 350 : Nat) : Int) : Int) = (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249 : Int) * ((1 * 2 ^ 280 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P00AtanP4 * (q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249) (((1 * 2 ^ 350 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) = (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249 : Int) * ((1 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P00AtanP4 * (q11EdgeS005G022082P00AtanDown ^ 2)) = q11EdgeS005G022082P00AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00AtanDown ^ 2) 4 q11EdgeS005G022082P00AtanP4 q11EdgeS005G022082P00AtanP5 q11EdgeS005G022082P00AtanP4_exact hBridge19
private theorem root158SharedFracBridge_9c26af206922a442 : q11EdgeS005G022082P00AtanP6 = N3.frac (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601) (((1 * 2 ^ 420 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanP6_exact : (q11EdgeS005G022082P00AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G022082P00AtanP6 := by
  have hBridge1 : q11EdgeS005G022082P00AtanP6 = N3.frac (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_9c26af206922a442
  have hBridge2 : q11EdgeS005G022082P00AtanP5 = N3.frac (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249) (((1 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_a98dcc5cce9bbbbb
  have hBridge3 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (1710019157 : Int) * (1710019157 : Int) * (((1 * 2 ^ 70 : Nat) : Int) : Int) = (2924165517306990649 : Int) * 34359738368 * 34359738368 := rfl
  have hBridge8 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G022082P00AtanDown ^ 2) = (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanDown) := pow_two q11EdgeS005G022082P00AtanDown
  have hBridge10 : (q11EdgeS005G022082P00AtanDown ^ 2) = N3.frac (2924165517306990649) (((1 * 2 ^ 70 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 70 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 70 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (213801012381097889625316892199422737951239880891452563816023814603574178529840450544688228249 : Int) * (2924165517306990649 : Int) * (((1 * 2 ^ 420 : Nat) : Int) : Int) = (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601 : Int) * ((1 * 2 ^ 350 : Nat) : Int) * ((1 * 2 ^ 70 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G022082P00AtanP5 * (q11EdgeS005G022082P00AtanDown ^ 2)) = N3.frac (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601) (((1 * 2 ^ 420 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601 : Int) * ((1 * 2 ^ 420 : Nat) : Int) = (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601 : Int) * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G022082P00AtanP5 * (q11EdgeS005G022082P00AtanDown ^ 2)) = q11EdgeS005G022082P00AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G022082P00AtanDown ^ 2) 5 q11EdgeS005G022082P00AtanP5 q11EdgeS005G022082P00AtanP6 q11EdgeS005G022082P00AtanP5_exact hBridge19
def q11EdgeS005G022082P00AtanSeries : QI := ⟨((2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Rat) / (585 * 2 ^ 455)), ((2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Rat) / (585 * 2 ^ 455))⟩
def q11EdgeS005G022082P00AtanShifted : QI := ⟨((2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Rat) / (585 * 2 ^ 455)), ((2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Rat) / (585 * 2 ^ 455))⟩
def q11EdgeS005G022082P00AtanPositive : QI := ⟨((2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Rat) / (585 * 2 ^ 455)), ((2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Rat) / (585 * 2 ^ 455))⟩
def q11EdgeS005G022082P00AtanValue : QI := ⟨((27337750765 : Rat) / 549755813888), ((13668875383 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_3e0a60f838f7d709 : q11EdgeS005G022082P00AtanSeries.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_9b83c00003f3d204 : q11EdgeS005G022082P00AtanSeries.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanSeries_exact : atser q11EdgeS005G022082P00AtanRatio = q11EdgeS005G022082P00AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G022082P00AtanRatio q11EdgeS005G022082P00AtanDown q11EdgeS005G022082P00AtanUp q11EdgeS005G022082P00AtanH0 q11EdgeS005G022082P00AtanP6 q11EdgeS005G022082P00AtanSeries
    q11EdgeS005G022082P00AtanDown_exact q11EdgeS005G022082P00AtanUp_exact q11EdgeS005G022082P00AtanH0_exact q11EdgeS005G022082P00AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P00AtanDown = N3.frac (1710019157) (34359738368) := by simp only [q11EdgeS005G022082P00AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G022082P00AtanUp = N3.frac (54720613025) (1099511627776) := by simp only [q11EdgeS005G022082P00AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G022082P00AtanH0 = N3.frac (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161) (((45 * 2 ^ 350 : Nat) : Int)) := root158SharedFracBridge_f301d0c2a6e94068
  have hBridge7 : q11EdgeS005G022082P00AtanP6 = N3.frac (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601) (((1 * 2 ^ 420 : Nat) : Int)) := root158SharedFracBridge_9c26af206922a442
  have hInt8 : 0 < (1 : Int) := by decide +kernel
  have hInt9 : 0 < (34359738368 : Int) := by decide +kernel
  have hInt10 : (0 : Int) * 34359738368 ≤ (1710019157 : Int) * 1 := by decide +kernel
  have hBridge11 : (0 : Rat) ≤ q11EdgeS005G022082P00AtanDown := by simpa only [hBridge1, hBridge4] using N3.le hInt8 hInt9 hInt10
  have hInt12 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((45 * 2 ^ 350 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 350 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt14 : (((45 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt15 : (1710019157 : Int) * (103122353847747660626338145155653907343132885711798738881151175473772891577605049560935995237244532824922161 : Int) * (((45 * 2 ^ 385 : Nat) : Int) : Int) = (176341200594581160972972846976014928418660206963867424415209256273220195664988586929134990706548911024132222343838277 : Int) * 34359738368 * ((45 * 2 ^ 350 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanH0) = N3.frac (176341200594581160972972846976014928418660206963867424415209256273220195664988586929134990706548911024132222343838277) (((45 * 2 ^ 385 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hInt17 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (((1 * 2 ^ 420 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 420 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt19 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (1710019157 : Int) * (625189547970131422991553982835764657189706710846980868541608491833167705253168115781038770340717332425820643601 : Int) * (((1 * 2 ^ 455 : Nat) : Int) : Int) = (1069086103785095197123227559848806748537936258759796980818649172628594823976647012927170314642350055570090582003779464357 : Int) * 34359738368 * ((1 * 2 ^ 420 : Nat) : Int) := rfl
  have hBridge21 : (q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanP6) = N3.frac (1069086103785095197123227559848806748537936258759796980818649172628594823976647012927170314642350055570090582003779464357) (((1 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt23 : (((1 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt26 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (1069086103785095197123227559848806748537936258759796980818649172628594823976647012927170314642350055570090582003779464357 : Int) * 1 * (((13 * 2 ^ 455 : Nat) : Int) : Int) = (1069086103785095197123227559848806748537936258759796980818649172628594823976647012927170314642350055570090582003779464357 : Int) * ((1 * 2 ^ 455 : Nat) : Int) * (13 : Int) := rfl
  have hBridge28 : ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanP6) / (13 : Rat)) = N3.frac (1069086103785095197123227559848806748537936258759796980818649172628594823976647012927170314642350055570090582003779464357) (((13 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge21 hBridge22).trans (N3.div hInt23 hInt26 hInt24 hInt25 hInt27)
  have hInt29 : (((45 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt30 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt31 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt32 : ((176341200594581160972972846976014928418660206963867424415209256273220195664988586929134990706548911024132222343838277 : Int) * ((13 * 2 ^ 455 : Nat) : Int) - (1069086103785095197123227559848806748537936258759796980818649172628594823976647012927170314642350055570090582003779464357 : Int) * ((45 * 2 ^ 385 : Nat) : Int)) * (((585 * 2 ^ 455 : Nat) : Int) : Int) = (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * ((45 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge33 : ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanH0) - ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanP6) / (13 : Rat))) = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge28).trans (N3.sub hInt29 hInt30 hInt31 hInt32)
  have hInt34 : (((45 * 2 ^ 385 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45 385 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 44)
  have hInt35 : (((13 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt36 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt37 : ((176341200594581160972972846976014928418660206963867424415209256273220195664988586929134990706548911024132222343838277 : Int) * ((13 * 2 ^ 455 : Nat) : Int) + (1069086103785095197123227559848806748537936258759796980818649172628594823976647012927170314642350055570090582003779464357 : Int) * ((45 * 2 ^ 385 : Nat) : Int)) * (((585 * 2 ^ 455 : Nat) : Int) : Int) = (2706430269519739234175040623790499154270749955400871514071890972806052606923055998992222125031090008547681664388407975205520139939296581889 : Int) * ((45 * 2 ^ 385 : Nat) : Int) * ((13 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge38 : ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanH0) + ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanP6) / (13 : Rat))) = N3.frac (2706430269519739234175040623790499154270749955400871514071890972806052606923055998992222125031090008547681664388407975205520139939296581889) (((585 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge28).trans (N3.add hInt34 hInt35 hInt36 hInt37)
  have hInt39 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (34359738368 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((54720613025 : Int) * 34359738368 - (1710019157 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 34359738368 := by decide +kernel
  have hBridge43 : (q11EdgeS005G022082P00AtanUp - q11EdgeS005G022082P00AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt45 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt47 : ((2706430269519739234175040623790499154270749955400871514071890972806052606923055998992222125031090008547681664388407975205520139939296581889 : Int) * 1099511627776 + (1 : Int) * ((585 * 2 ^ 455 : Nat) : Int)) * (((585 * 2 ^ 455 : Nat) : Int) : Int) = (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * ((585 * 2 ^ 455 : Nat) : Int) * 1099511627776 := rfl
  have hBridge48 : (((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanH0) + ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P00AtanUp - q11EdgeS005G022082P00AtanDown)) = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge38 hBridge43).trans (N3.add hInt44 hInt45 hInt46 hInt47)
  have hInt49 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge50 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt49
  have hBridge51 : q11EdgeS005G022082P00AtanSeries.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3e0a60f838f7d709
  have hBridge52 : q11EdgeS005G022082P00AtanSeries.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b83c00003f3d204
  have hInt53 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt54 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt55 : (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * ((585 * 2 ^ 455 : Nat) : Int) = (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge56 : ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanH0) - ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanP6) / (13 : Rat))) = q11EdgeS005G022082P00AtanSeries.lo := by simpa only [hBridge33, hBridge51] using N3.eq hInt53 hInt54 hInt55
  have hInt57 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt58 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt59 : (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * ((585 * 2 ^ 455 : Nat) : Int) = (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge60 : (((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanH0) + ((q11EdgeS005G022082P00AtanDown * q11EdgeS005G022082P00AtanP6) / (13 : Rat))) + (q11EdgeS005G022082P00AtanUp - q11EdgeS005G022082P00AtanDown)) = q11EdgeS005G022082P00AtanSeries.hi := by simpa only [hBridge48, hBridge52] using N3.eq hInt57 hInt58 hInt59
  simp only [q11QIFields082, q11AtserFinish082, abs_of_nonneg hBridge11, nAtan, hBridge50]
  exact ⟨hBridge56, hBridge60⟩
private theorem root158SharedFracBridge_acc61ebc0c9bf397 : q11EdgeS005G022082P00AtanShifted.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_de069cce5e05971d : q11EdgeS005G022082P00AtanShifted.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanShifted_exact : atanS q11EdgeS005G022082P00AtanReduced = q11EdgeS005G022082P00AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G022082P00AtanReduced q11EdgeS005G022082P00AtanRatio q11EdgeS005G022082P00AtanIndex q11EdgeS005G022082P00AtanSeries q11EdgeS005G022082P00AtanShifted
    q11EdgeS005G022082P00AtanIndex_exact q11EdgeS005G022082P00AtanRatio_exact q11EdgeS005G022082P00AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P00AtanSeries.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3e0a60f838f7d709
  have hBridge5 : q11EdgeS005G022082P00AtanSeries.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_9b83c00003f3d204
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt8 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt9 : ((0 : Int) * ((585 * 2 ^ 455 : Nat) : Int) + (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * 1) * (((585 * 2 ^ 455 : Nat) : Int) : Int) = (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * 1 * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge10 : ((0 : Rat) + q11EdgeS005G022082P00AtanSeries.lo) = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge4).trans (N3.add hInt6 hInt7 hInt8 hInt9)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt13 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : ((0 : Int) * ((585 * 2 ^ 455 : Nat) : Int) + (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * 1) * (((585 * 2 ^ 455 : Nat) : Int) : Int) = (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * 1 * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge15 : ((0 : Rat) + q11EdgeS005G022082P00AtanSeries.hi) = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge5).trans (N3.add hInt11 hInt12 hInt13 hInt14)
  have hBridge16 : q11EdgeS005G022082P00AtanShifted.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_acc61ebc0c9bf397
  have hBridge17 : q11EdgeS005G022082P00AtanShifted.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_de069cce5e05971d
  have hInt18 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt20 : (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * ((585 * 2 ^ 455 : Nat) : Int) = (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge21 : ((0 : Rat) + q11EdgeS005G022082P00AtanSeries.lo) = q11EdgeS005G022082P00AtanShifted.lo := by simpa only [hBridge10, hBridge16] using N3.eq hInt18 hInt19 hInt20
  have hInt22 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt23 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt24 : (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * ((585 * 2 ^ 455 : Nat) : Int) = (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge25 : ((0 : Rat) + q11EdgeS005G022082P00AtanSeries.hi) = q11EdgeS005G022082P00AtanShifted.hi := by simpa only [hBridge15, hBridge17] using N3.eq hInt22 hInt23 hInt24
  simp only [q11QIFields082, q11EdgeS005G022082P00AtanIndex, atTab, add, pt]
  exact ⟨hBridge21, hBridge25⟩
private theorem root158SharedFracBridge_3c2755ec8166880e : q11EdgeS005G022082P00AtanPositive.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_e7590d1721e303aa : q11EdgeS005G022082P00AtanPositive.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := by simp only [q11EdgeS005G022082P00AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G022082P00AtanPositive_exact : atanP q11EdgeS005G022082P00AtanMagnitude = q11EdgeS005G022082P00AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G022082P00AtanMagnitude q11EdgeS005G022082P00AtanReduced q11EdgeS005G022082P00AtanShifted q11EdgeS005G022082P00AtanPositive
    q11EdgeS005G022082P00AtanReduced_exact q11EdgeS005G022082P00AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P00AtanMagnitude = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (25918983190697866077 : Int) * 1 ≤ (1 : Int) * 520795031762500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G022082P00AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P00AtanShifted.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_acc61ebc0c9bf397
  have hBridge10 : q11EdgeS005G022082P00AtanShifted.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_de069cce5e05971d
  have hBridge11 : q11EdgeS005G022082P00AtanPositive.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3c2755ec8166880e
  have hBridge12 : q11EdgeS005G022082P00AtanPositive.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e7590d1721e303aa
  have hInt13 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt14 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt15 : (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * ((585 * 2 ^ 455 : Nat) : Int) = (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G022082P00AtanShifted.lo = q11EdgeS005G022082P00AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt18 : (((585 * 2 ^ 455 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt19 : (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * ((585 * 2 ^ 455 : Nat) : Int) = (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * ((585 * 2 ^ 455 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G022082P00AtanShifted.hi = q11EdgeS005G022082P00AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G022082P00AtanValue_exact : atanI q11EdgeS005G022082P00AtanArgument = q11EdgeS005G022082P00AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G022082P00AtanArgument q11EdgeS005G022082P00AtanMagnitude q11EdgeS005G022082P00AtanPositive q11EdgeS005G022082P00AtanValue
    q11EdgeS005G022082P00AtanMagnitude_exact q11EdgeS005G022082P00AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P00AtanArgument = N3.frac (25918983190697866077) (520795031762500000000) := by simp only [q11EdgeS005G022082P00AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (520795031762500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 520795031762500000000 ≤ (25918983190697866077 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G022082P00AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G022082P00AtanPositive.lo = N3.frac (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_3c2755ec8166880e
  have hBridge10 : q11EdgeS005G022082P00AtanPositive.hi = N3.frac (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169) (((585 * 2 ^ 455 : Nat) : Int)) := root158SharedFracBridge_e7590d1721e303aa
  have hInt11 : 0 < ((585 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt12 : (54675501530 : Int) * ((585 * 2 ^ 455 : Nat) : Int) ≤ (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 44183597926190107953551772624570966140228627404184526047289604140339252448006987384407182359753568756302838941596379696521744686204619587584 rfl
  have hInt13 : (2706430269519739137957291283131931413180269569008264145657627684424324333244630462418687967132858845102353346576902973897367759599144789759 : Int) * 1099511627776 < ((54675501530 : Int)+1) * ((585 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 10242085749064936010781594110082813392172037684081850306588381974307017445924249114258003517693047032887058676280831707141326283746045853695 rfl
  have hBridge14 : (rdn q11EdgeS005G022082P00AtanPositive.lo) = N3.frac (54675501530) 1099511627776 := root129_rdn_cert (54675501530 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((585 * 2 ^ 455) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 585 455 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 584)
  have hInt16 : ((54675501532 : Int)-1) * ((585 * 2 ^ 455 : Nat) : Int) < (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 44183703718724306444204329471728377080565795662202882151722167188627329338779750856228735830656815855978556870288012783371102221984505790463 rfl
  have hInt17 : (2706430269569239105118054438880018572536243850863222456732256350506087108713203504639997118606480176625407544917795605161953889009119271169 : Int) * 1099511627776 ≤ (54675501532 : Int) * ((585 * 2 ^ 455 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 10241979956530737520129037262925402451834869426063494202155818926018940555151485642436450046789799933211340747589198620291968747966159650816 rfl
  have hBridge18 : (rup q11EdgeS005G022082P00AtanPositive.hi) = N3.frac (54675501532) 1099511627776 := root129_rup_cert (54675501532 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G022082P00AtanValue.lo = N3.frac (27337750765) (549755813888) := by simp only [q11EdgeS005G022082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G022082P00AtanValue.hi = N3.frac (13668875383) (274877906944) := by simp only [q11EdgeS005G022082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (54675501530 : Int) * 549755813888 = (27337750765 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G022082P00AtanPositive.lo) = q11EdgeS005G022082P00AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (54675501532 : Int) * 274877906944 = (13668875383 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G022082P00AtanPositive.hi) = q11EdgeS005G022082P00AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G022082P00 : EV := ⟨⟨((-6751092765 : Rat) / 1099511627776), ((-3375546381 : Rat) / 549755813888)⟩, ⟨((-38888252513 : Rat) / 274877906944), ((-311106020065 : Rat) / 2199023255552)⟩, ⟨((27337750765 : Rat) / 549755813888), ((13668875383 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G022082P00AtU_exact : edge q11EdgeS005G022082P00U q11EdgeS005G022082Y = q11EdgeS005G022082P00 := by
  refine q11Edge082_exact q11EdgeS005G022082P00U q11EdgeS005G022082Y q11EdgeS005G022082P00LogArgument q11EdgeS005G022082P00AtanArgument q11EdgeS005G022082P00LogValue q11EdgeS005G022082P00AtanValue q11EdgeS005G022082P00
    q11EdgeS005G022082P00LogArgument_exact q11EdgeS005G022082P00AtanArgument_exact q11EdgeS005G022082P00LogValue_exact q11EdgeS005G022082P00AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G022082P00U = N3.frac (77756949572093598231) (1802050350894318845000) := by simp only [q11EdgeS005G022082P00U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt18 : (0 : Int) * 1802050350894318845000 ≤ (77756949572093598231 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G022082P00U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (360410070178863769 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 360410070178863769 ≤ (312477019057500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G022082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G022082P00LogValue.lo = N3.frac (-38888252513) (137438953472) := by simp only [q11EdgeS005G022082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G022082P00LogValue.hi = N3.frac (-311106020065) (1099511627776) := by simp only [q11EdgeS005G022082P00LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-38888252513 : Int) * (274877906944 : Int) = (-38888252513 : Int) * 2 * 137438953472 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.lo) = N3.frac (-38888252513) (274877906944) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-311106020065 : Int) * (2199023255552 : Int) = (-311106020065 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.hi) = N3.frac (-311106020065) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G022082P00AtanValue.lo = N3.frac (27337750765) (549755813888) := by simp only [q11EdgeS005G022082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G022082P00AtanValue.hi = N3.frac (13668875383) (274877906944) := by simp only [q11EdgeS005G022082P00AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-38888252513 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (-313766159457 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.lo) - (1 : Rat)) = N3.frac (-313766159457) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (77756949572093598231 : Int) * (-313766159457 : Int) * (495343828661531122654175559680000 : Int) = (-24397499438327427859876839120567 : Int) * 1802050350894318845000 * 274877906944 := by decide +kernel
  have hBridge47 : (q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.lo) - (1 : Rat))) = N3.frac (-24397499438327427859876839120567) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (312477019057500000 : Int) * (27337750765 : Int) * (6191797858269139033177194496 : Int) = (266950589587002818874609375 : Int) * 360410070178863769 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.lo) = N3.frac (266950589587002818874609375) (6191797858269139033177194496) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (6191797858269139033177194496 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (495343828661531122654175559680000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-24397499438327427859876839120567 : Int) * 6191797858269139033177194496 + (266950589587002818874609375 : Int) * 495343828661531122654175559680000) * (495343828661531122654175559680000 : Int) = (-3041452271367202349908089120567 : Int) * 495343828661531122654175559680000 * 6191797858269139033177194496 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.lo)) = N3.frac (-3041452271367202349908089120567) (495343828661531122654175559680000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-311106020065 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-2510129275617 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.hi) - (1 : Rat)) = N3.frac (-2510129275617) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (1802050350894318845000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (77756949572093598231 : Int) * (-2510129275617 : Int) * (3962750629292248981233404477440000 : Int) = (-195179995503586901845703062633527 : Int) * 1802050350894318845000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.hi) - (1 : Rat))) = N3.frac (-195179995503586901845703062633527) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (360410070178863769 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (3095898929134569516588597248 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (312477019057500000 : Int) * (13668875383 : Int) * (3095898929134569516588597248 : Int) = (133475294798383862860078125 : Int) * 360410070178863769 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.hi) = N3.frac (133475294798383862860078125) (3095898929134569516588597248) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (3095898929134569516588597248 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (3962750629292248981233404477440000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-195179995503586901845703062633527 : Int) * 3095898929134569516588597248 + (133475294798383862860078125 : Int) * 3962750629292248981233404477440000) * (3962750629292248981233404477440000 : Int) = (-24331618161655557384803062633527 : Int) * 3962750629292248981233404477440000 * 3095898929134569516588597248 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.hi)) = N3.frac (-24331618161655557384803062633527) (3962750629292248981233404477440000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (495343828661531122654175559680000 : Nat) := by decide +kernel
  have hInt79 : (-6751092765 : Int) * 495343828661531122654175559680000 ≤ (-3041452271367202349908089120567 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (-3041452271367202349908089120567 : Int) * 1099511627776 < ((-6751092765 : Int)+1) * 495343828661531122654175559680000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.lo))) = N3.frac (-6751092765) 1099511627776 := root129_rdn_cert (-6751092765 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (3962750629292248981233404477440000 : Nat) := by decide +kernel
  have hInt83 : ((-6751092762 : Int)-1) * 3962750629292248981233404477440000 < (-24331618161655557384803062633527 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (-24331618161655557384803062633527 : Int) * 1099511627776 ≤ (-6751092762 : Int) * 3962750629292248981233404477440000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.hi))) = N3.frac (-6751092762) 1099511627776 := root129_rup_cert (-6751092762 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G022082P00.g.lo = N3.frac (-6751092765) (1099511627776) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (-6751092765 : Int) * 1099511627776 = (-6751092765 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.lo) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.lo))) = q11EdgeS005G022082P00.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G022082P00.g.hi = N3.frac (-3375546381) (549755813888) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (-6751092762 : Int) * 549755813888 = (-3375546381 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G022082P00U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.hi) - (1 : Rat))) + (q11EdgeS005G022082Y * q11EdgeS005G022082P00AtanValue.hi))) = q11EdgeS005G022082P00.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G022082P00.l.lo = N3.frac (-38888252513) (274877906944) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-38888252513 : Int) * 274877906944 = (-38888252513 : Int) * 274877906944 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.lo) = q11EdgeS005G022082P00.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G022082P00.l.hi = N3.frac (-311106020065) (2199023255552) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-311106020065 : Int) * 2199023255552 = (-311106020065 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G022082P00LogValue.hi) = q11EdgeS005G022082P00.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G022082P00.a.lo = N3.frac (27337750765) (549755813888) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (27337750765 : Int) * 549755813888 = (27337750765 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G022082P00AtanValue.lo = q11EdgeS005G022082P00.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G022082P00.a.hi = N3.frac (13668875383) (274877906944) := by simp only [q11EdgeS005G022082P00, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (13668875383 : Int) * 274877906944 = (13668875383 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G022082P00AtanValue.hi = q11EdgeS005G022082P00.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G022082P00_exact : edge (q11EdgeS005G022082X - pinnedEdge 0) q11EdgeS005G022082Y = q11EdgeS005G022082P00 := by
  rw [q11EdgeS005G022082P00U_exact]
  exact q11EdgeS005G022082P00AtU_exact

end Li2Lean.P0.Q11Data
end
