/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G019.Coordinates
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

def q11EdgeS005G019082P03U : Rat := ((-15187040676431097249 : Rat) / 84004946370525151250)
def q11EdgeS005G019082P03LogArgument : Rat := ((6834289000145677127507564151736095368001 : Rat) / 7056831014714806782085052708835376562500)
def q11EdgeS005G019082P03AtanArgument : Rat := ((-5062346892143699083 : Rat) / 27087600270312500000)
theorem q11EdgeS005G019082P03U_exact : q11EdgeS005G019082X - pinnedEdge 3 = q11EdgeS005G019082P03U := by
  have hBridge1 : q11EdgeS005G019082X = N3.frac (149264203220588489129) (336019785482100605000) := by simp only [q11EdgeS005G019082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 3 = N3.frac (20) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (336019785482100605000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((149264203220588489129 : Int) * 32 - (20 : Int) * 336019785482100605000) * (84004946370525151250 : Int) = (-15187040676431097249 : Int) * 336019785482100605000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082X - pinnedEdge 3) = N3.frac (-15187040676431097249) (84004946370525151250) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G019082P03U = N3.frac (-15187040676431097249) (84004946370525151250) := by simp only [q11EdgeS005G019082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (-15187040676431097249 : Int) * 84004946370525151250 = (-15187040676431097249 : Int) * 84004946370525151250 := by decide +kernel
  have hBridge12 : (q11EdgeS005G019082X - pinnedEdge 3) = q11EdgeS005G019082P03U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G019082P03LogArgument_exact : q11EdgeS005G019082P03U ^ 2 + q11EdgeS005G019082Y ^ 2 = q11EdgeS005G019082P03LogArgument := by
  have hBridge1 : q11EdgeS005G019082P03U = N3.frac (-15187040676431097249) (84004946370525151250) := by simp only [q11EdgeS005G019082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-15187040676431097249 : Int) * (-15187040676431097249 : Int) * (7056831014714806782085052708835376562500 : Int) = (230646204507572719887935245486095368001 : Int) * 84004946370525151250 * 84004946370525151250 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03U * q11EdgeS005G019082P03U) = N3.frac (230646204507572719887935245486095368001) (7056831014714806782085052708835376562500) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03U ^ 2) = (q11EdgeS005G019082P03U * q11EdgeS005G019082P03U) := pow_two q11EdgeS005G019082P03U
  have hBridge8 : (q11EdgeS005G019082P03U ^ 2) = N3.frac (230646204507572719887935245486095368001) (7056831014714806782085052708835376562500) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (65010240648750000 : Int) * (65010240648750000 : Int) * (4516371849417476340534433733654641 : Int) = (4226331389208386820876562500000000 : Int) * 67203957096420121 * 67203957096420121 := by decide +kernel
  have hBridge14 : (q11EdgeS005G019082Y * q11EdgeS005G019082Y) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G019082Y ^ 2) = (q11EdgeS005G019082Y * q11EdgeS005G019082Y) := pow_two q11EdgeS005G019082Y
  have hBridge16 : (q11EdgeS005G019082Y ^ 2) = N3.frac (4226331389208386820876562500000000) (4516371849417476340534433733654641) := hBridge15.trans hBridge14
  have hInt17 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (4516371849417476340534433733654641 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((230646204507572719887935245486095368001 : Int) * 4516371849417476340534433733654641 + (4226331389208386820876562500000000 : Int) * 7056831014714806782085052708835376562500) * (7056831014714806782085052708835376562500 : Int) = (6834289000145677127507564151736095368001 : Int) * 7056831014714806782085052708835376562500 * 4516371849417476340534433733654641 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G019082P03U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G019082P03LogArgument = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := by simp only [q11EdgeS005G019082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (6834289000145677127507564151736095368001 : Int) * 7056831014714806782085052708835376562500 = (6834289000145677127507564151736095368001 : Int) * 7056831014714806782085052708835376562500 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G019082P03U ^ 2) + (q11EdgeS005G019082Y ^ 2)) = q11EdgeS005G019082P03LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G019082P03AtanArgument_exact : q11EdgeS005G019082P03U / q11EdgeS005G019082Y = q11EdgeS005G019082P03AtanArgument := by
  have hBridge1 : q11EdgeS005G019082P03U = N3.frac (-15187040676431097249) (84004946370525151250) := by simp only [q11EdgeS005G019082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (65010240648750000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-15187040676431097249 : Int) * 67203957096420121 * (27087600270312500000 : Int) = (-5062346892143699083 : Int) * 84004946370525151250 * (65010240648750000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P03U / q11EdgeS005G019082Y) = N3.frac (-5062346892143699083) (27087600270312500000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G019082P03AtanArgument = N3.frac (-5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (-5062346892143699083 : Int) * 27087600270312500000 = (-5062346892143699083 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P03U / q11EdgeS005G019082Y) = q11EdgeS005G019082P03AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G019082P03LogK : Int := 0
def q11EdgeS005G019082P03LogDown : Rat := ((1064837773155 : Rat) / 1099511627776)
def q11EdgeS005G019082P03LogUp : Rat := ((266209443289 : Rat) / 274877906944)
def q11EdgeS005G019082P03LogY : Rat := ((-34673854621 : Rat) / 2164349400931)
theorem q11EdgeS005G019082P03LogK_exact : logRed q11EdgeS005G019082P03LogArgument = q11EdgeS005G019082P03LogK := by
  have hBridge1 : q11EdgeS005G019082P03LogArgument = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := by simp only [q11EdgeS005G019082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (7056831014714806782085052708835376562500 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (-2765220990102024681365082809347060430499 : Int) * 6834289000145677127507564151736095368001 + (2678017846285349676261073316202988536649 : Int) * 7056831014714806782085052708835376562500 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G019082P03LogArgument.num = (6834289000145677127507564151736095368001 : Int) ∧ q11EdgeS005G019082P03LogArgument.den = (7056831014714806782085052708835376562500 : Nat) := N3.canonical hInt2 (-2765220990102024681365082809347060430499) (2678017846285349676261073316202988536649) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 132 ≤ 6834289000145677127507564151736095368001 := by decide +kernel
  have hInt6 : (6834289000145677127507564151736095368001 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 6834289000145677127507564151736095368001 = 132 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 132 ≤ 7056831014714806782085052708835376562500 := by decide +kernel
  have hInt9 : (7056831014714806782085052708835376562500 : Nat) < 2 ^ (132 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 7056831014714806782085052708835376562500 = 132 := N3.log2 hInt8 hInt9
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge14 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (0 : Int) = (1 : Rat) := hBridge14
  have hBridge16 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge15.trans hBridge11
  have hInt17 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (6834289000145677127507564151736095368001 : Int) * 1 * (7056831014714806782085052708835376562500 : Int) = (6834289000145677127507564151736095368001 : Int) * 7056831014714806782085052708835376562500 * (1 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P03LogArgument / pow2z (0 : Int)) = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (7056831014714806782085052708835376562500 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (6834289000145677127507564151736095368001 : Int) * 3 ≤ (4 : Int) * 7056831014714806782085052708835376562500 := by decide +kernel
  have hBridge42 : (q11EdgeS005G019082P03LogArgument / pow2z (0 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (3 : Int) := by decide +kernel
  have hInt44 : 0 < (7056831014714806782085052708835376562500 : Int) := by decide +kernel
  have hInt45 : (2 : Int) * 7056831014714806782085052708835376562500 ≤ (6834289000145677127507564151736095368001 : Int) * 3 := by decide +kernel
  have hBridge46 : ((2 : Rat) / (3 : Rat)) ≤ (q11EdgeS005G019082P03LogArgument / pow2z (0 : Int)) := by simpa only [hBridge38, hBridge22] using N3.le hInt43 hInt44 hInt45
  have hInt47 : (132 : Int) - 132 = 0 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G019082P03LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G019082P03LogArgument.den : Int) = 0 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 6834289000145677127507564151736095368001 : Int) - (Nat.log2 7056831014714806782085052708835376562500 : Int)) = 0
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_middle q11EdgeS005G019082P03LogArgument (0) he hBridge42 hBridge46
theorem q11EdgeS005G019082P03LogDown_exact : rdn (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK) = q11EdgeS005G019082P03LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogArgument = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := by simp only [q11EdgeS005G019082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6834289000145677127507564151736095368001 : Int) * 1 * (7056831014714806782085052708835376562500 : Int) = (6834289000145677127507564151736095368001 : Int) * 7056831014714806782085052708835376562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK) = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7056831014714806782085052708835376562500 : Nat) := by decide +kernel
  have hInt17 : (1064837773155 : Int) * 7056831014714806782085052708835376562500 ≤ (6834289000145677127507564151736095368001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6834289000145677127507564151736095368001 : Int) * 1099511627776 < ((1064837773155 : Int)+1) * 7056831014714806782085052708835376562500 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK)) = N3.frac (1064837773155) 1099511627776 := root129_rdn_cert (1064837773155 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P03LogDown = N3.frac (1064837773155) (1099511627776) := by simp only [q11EdgeS005G019082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1064837773155 : Int) * 1099511627776 = (1064837773155 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK)) = q11EdgeS005G019082P03LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P03LogUp_exact : rup (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK) = q11EdgeS005G019082P03LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G019082P03LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G019082P03LogK]
  have hBridge8 : pow2z q11EdgeS005G019082P03LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogArgument = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := by simp only [q11EdgeS005G019082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (7056831014714806782085052708835376562500 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6834289000145677127507564151736095368001 : Int) * 1 * (7056831014714806782085052708835376562500 : Int) = (6834289000145677127507564151736095368001 : Int) * 7056831014714806782085052708835376562500 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK) = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (7056831014714806782085052708835376562500 : Nat) := by decide +kernel
  have hInt17 : ((1064837773156 : Int)-1) * 7056831014714806782085052708835376562500 < (6834289000145677127507564151736095368001 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (6834289000145677127507564151736095368001 : Int) * 1099511627776 ≤ (1064837773156 : Int) * 7056831014714806782085052708835376562500 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK)) = N3.frac (1064837773156) 1099511627776 := root129_rup_cert (1064837773156 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G019082P03LogUp = N3.frac (266209443289) (274877906944) := by simp only [q11EdgeS005G019082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1064837773156 : Int) * 274877906944 = (266209443289 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G019082P03LogArgument / pow2z q11EdgeS005G019082P03LogK)) = q11EdgeS005G019082P03LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G019082P03LogY_exact : logCoordinate q11EdgeS005G019082P03LogDown = q11EdgeS005G019082P03LogY := by
  have hBridge1 : q11EdgeS005G019082P03LogDown = N3.frac (1064837773155) (1099511627776) := by simp only [q11EdgeS005G019082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((1064837773155 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-34673854621 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G019082P03LogDown - (1 : Rat)) = N3.frac (-34673854621) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((1064837773155 : Int) * 1 + (1 : Int) * 1099511627776) * (1099511627776 : Int) = (2164349400931 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G019082P03LogDown + (1 : Rat)) = N3.frac (2164349400931) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (-34673854621 : Int) * 1099511627776 * (2164349400931 : Int) = (-34673854621 : Int) * 1099511627776 * (2164349400931 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G019082P03LogDown - (1 : Rat)) / (q11EdgeS005G019082P03LogDown + (1 : Rat))) = N3.frac (-34673854621) (2164349400931) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G019082P03LogDown = ((q11EdgeS005G019082P03LogDown - (1 : Rat)) / (q11EdgeS005G019082P03LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G019082P03LogDown = N3.frac (-34673854621) (2164349400931) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-34673854621 : Int) * 2164349400931 = (-34673854621 : Int) * 2164349400931 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G019082P03LogDown = q11EdgeS005G019082P03LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G019082P03LogH0 : Rat := ((1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484 : Rat) / 1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495)
def q11EdgeS005G019082P03LogH1 : Rat := ((79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429 : Rat) / 238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295)
def q11EdgeS005G019082P03LogH2 : Rat := ((10178389209317147685782383806755754731318992886412942263370522621679488851104 : Rat) / 50882616133375259539239333966450224249748568550970885796863312445568227195095)
def q11EdgeS005G019082P03LogH3 : Rat := ((2172858209591652619013864822158926479381124301328159 : Rat) / 15206971207228729434225672905732279732835300088166853)
def q11EdgeS005G019082P03LogH4 : Rat := ((51539312108162668607817140 : Rat) / 463756424601727479783009339)
def q11EdgeS005G019082P03LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P03LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P03LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P03LogP1 : Rat := ((1202276194278243053641 : Rat) / 4684408329310378583666761)
def q11EdgeS005G019082P03LogP2 : Rat := ((1445468047328175635154297841607468403356881 : Rat) / 21943681395712452286039932042903722558203896231121)
def q11EdgeS005G019082P03LogP3 : Rat := ((1737851822892522315025926911733148493617245065012355264549453721 : Rat) / 102793163905808605129776432255454998484340542527213910700733964536501469081)
def q11EdgeS005G019082P03LogP4 : Rat := ((2089377875846728997946634137038252196550086598115698515185255642664800271389450048161 : Rat) / 481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641)
def q11EdgeS005G019082P03LogP5 : Rat := ((2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201 : Rat) / 2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801)
def q11EdgeS005G019082P03LogP6 : Rat := ((3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841 : Rat) / 10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561)
theorem q11EdgeS005G019082P03LogH6_exact : hsum (q11EdgeS005G019082P03LogY ^ 2) 6 0 = q11EdgeS005G019082P03LogH6 := by
  have hBridge1 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge8 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G019082P03LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G019082P03LogH5_exact : hsum (q11EdgeS005G019082P03LogY ^ 2) 5 1 = q11EdgeS005G019082P03LogH5 := by
  have hBridge1 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge8 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P03LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P03LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1202276194278243053641 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 4684408329310378583666761 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH6)) = q11EdgeS005G019082P03LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 5 0 q11EdgeS005G019082P03LogH6 q11EdgeS005G019082P03LogH5 q11EdgeS005G019082P03LogH6_exact hBridge32
theorem q11EdgeS005G019082P03LogH4_exact : hsum (q11EdgeS005G019082P03LogY ^ 2) 4 2 = q11EdgeS005G019082P03LogH4 := by
  have hBridge1 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge8 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogH4 = N3.frac (51539312108162668607817140) (463756424601727479783009339) := by simp only [q11EdgeS005G019082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P03LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P03LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (51528491622414164420334371 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1202276194278243053641 : Int) * (1 : Int) * (51528491622414164420334371 : Int) = (1202276194278243053641 : Int) * 4684408329310378583666761 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH5) = N3.frac (1202276194278243053641) (51528491622414164420334371) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (51528491622414164420334371 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (463756424601727479783009339 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 51528491622414164420334371 + (1202276194278243053641 : Int) * 9) * (463756424601727479783009339 : Int) = (51539312108162668607817140 : Int) * 9 * 51528491622414164420334371 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH5)) = N3.frac (51539312108162668607817140) (463756424601727479783009339) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (463756424601727479783009339 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (463756424601727479783009339 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (51539312108162668607817140 : Int) * 463756424601727479783009339 = (51539312108162668607817140 : Int) * 463756424601727479783009339 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH5)) = q11EdgeS005G019082P03LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 4 1 q11EdgeS005G019082P03LogH5 q11EdgeS005G019082P03LogH4 q11EdgeS005G019082P03LogH5_exact hBridge32
theorem q11EdgeS005G019082P03LogH3_exact : hsum (q11EdgeS005G019082P03LogY ^ 2) 3 3 = q11EdgeS005G019082P03LogH3 := by
  have hBridge1 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge8 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogH3 = N3.frac (2172858209591652619013864822158926479381124301328159) (15206971207228729434225672905732279732835300088166853) := by simp only [q11EdgeS005G019082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P03LogH4 = N3.frac (51539312108162668607817140) (463756424601727479783009339) := by simp only [q11EdgeS005G019082P03LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (463756424601727479783009339 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (2172424458175532776317953272247468533262185726880979 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1202276194278243053641 : Int) * (51539312108162668607817140 : Int) * (2172424458175532776317953272247468533262185726880979 : Int) = (61964488017120385130221415922563731276939206740 : Int) * 4684408329310378583666761 * 463756424601727479783009339 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH4) = N3.frac (61964488017120385130221415922563731276939206740) (2172424458175532776317953272247468533262185726880979) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2172424458175532776317953272247468533262185726880979 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (15206971207228729434225672905732279732835300088166853 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 2172424458175532776317953272247468533262185726880979 + (61964488017120385130221415922563731276939206740 : Int) * 7) * (15206971207228729434225672905732279732835300088166853 : Int) = (2172858209591652619013864822158926479381124301328159 : Int) * 7 * 2172424458175532776317953272247468533262185726880979 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH4)) = N3.frac (2172858209591652619013864822158926479381124301328159) (15206971207228729434225672905732279732835300088166853) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (15206971207228729434225672905732279732835300088166853 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (15206971207228729434225672905732279732835300088166853 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (2172858209591652619013864822158926479381124301328159 : Int) * 15206971207228729434225672905732279732835300088166853 = (2172858209591652619013864822158926479381124301328159 : Int) * 15206971207228729434225672905732279732835300088166853 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH4)) = q11EdgeS005G019082P03LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 3 2 q11EdgeS005G019082P03LogH4 q11EdgeS005G019082P03LogH3 q11EdgeS005G019082P03LogH4_exact hBridge32
theorem q11EdgeS005G019082P03LogH2_exact : hsum (q11EdgeS005G019082P03LogY ^ 2) 2 4 = q11EdgeS005G019082P03LogH2 := by
  have hBridge1 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge8 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogH2 = N3.frac (10178389209317147685782383806755754731318992886412942263370522621679488851104) (50882616133375259539239333966450224249748568550970885796863312445568227195095) := by simp only [q11EdgeS005G019082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P03LogH3 = N3.frac (2172858209591652619013864822158926479381124301328159) (15206971207228729434225672905732279732835300088166853) := by simp only [q11EdgeS005G019082P03LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (15206971207228729434225672905732279732835300088166853 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (10176523226675051907847866793290044849949713710194177159372662489113645439019 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1202276194278243053641 : Int) * (2172858209591652619013864822158926479381124301328159 : Int) * (10176523226675051907847866793290044849949713710194177159372662489113645439019 : Int) = (373196528419155586903402693141976273855835243753020799572026513168682417 : Int) * 4684408329310378583666761 * 15206971207228729434225672905732279732835300088166853 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH3) = N3.frac (373196528419155586903402693141976273855835243753020799572026513168682417) (10176523226675051907847866793290044849949713710194177159372662489113645439019) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (10176523226675051907847866793290044849949713710194177159372662489113645439019 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (50882616133375259539239333966450224249748568550970885796863312445568227195095 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 10176523226675051907847866793290044849949713710194177159372662489113645439019 + (373196528419155586903402693141976273855835243753020799572026513168682417 : Int) * 5) * (50882616133375259539239333966450224249748568550970885796863312445568227195095 : Int) = (10178389209317147685782383806755754731318992886412942263370522621679488851104 : Int) * 5 * 10176523226675051907847866793290044849949713710194177159372662489113645439019 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH3)) = N3.frac (10178389209317147685782383806755754731318992886412942263370522621679488851104) (50882616133375259539239333966450224249748568550970885796863312445568227195095) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (50882616133375259539239333966450224249748568550970885796863312445568227195095 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (50882616133375259539239333966450224249748568550970885796863312445568227195095 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (10178389209317147685782383806755754731318992886412942263370522621679488851104 : Int) * 50882616133375259539239333966450224249748568550970885796863312445568227195095 = (10178389209317147685782383806755754731318992886412942263370522621679488851104 : Int) * 50882616133375259539239333966450224249748568550970885796863312445568227195095 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH3)) = q11EdgeS005G019082P03LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 2 3 q11EdgeS005G019082P03LogH3 q11EdgeS005G019082P03LogH2 q11EdgeS005G019082P03LogH3_exact hBridge32
theorem q11EdgeS005G019082P03LogH1_exact : hsum (q11EdgeS005G019082P03LogY ^ 2) 1 5 = q11EdgeS005G019082P03LogH1 := by
  have hBridge1 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge8 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogH1 = N3.frac (79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429) (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295) := by simp only [q11EdgeS005G019082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P03LogH2 = N3.frac (10178389209317147685782383806755754731318992886412942263370522621679488851104) (50882616133375259539239333966450224249748568550970885796863312445568227195095) := by simp only [q11EdgeS005G019082P03LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (50882616133375259539239333966450224249748568550970885796863312445568227195095 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1202276194278243053641 : Int) * (10178389209317147685782383806755754731318992886412942263370522621679488851104 : Int) * (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) = (12237235042460555753345359015949807116563682609281456617123151263647358019052919784083191734069664 : Int) * 4684408329310378583666761 * 50882616133375259539239333966450224249748568550970885796863312445568227195095 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH2) = N3.frac (12237235042460555753345359015949807116563682609281456617123151263647358019052919784083191734069664) (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 + (12237235042460555753345359015949807116563682609281456617123151263647358019052919784083191734069664 : Int) * 3) * (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) = (79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429 : Int) * 3 * 238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH2)) = N3.frac (79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429) (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429 : Int) * 238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 = (79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429 : Int) * 238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH2)) = q11EdgeS005G019082P03LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 1 4 q11EdgeS005G019082P03LogH2 q11EdgeS005G019082P03LogH1 q11EdgeS005G019082P03LogH2_exact hBridge32
theorem q11EdgeS005G019082P03LogH0_exact : hsum (q11EdgeS005G019082P03LogY ^ 2) 0 6 = q11EdgeS005G019082P03LogH0 := by
  have hBridge1 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge6 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge8 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G019082P03LogH0 = N3.frac (1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484) (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495) := by simp only [q11EdgeS005G019082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G019082P03LogH1 = N3.frac (79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429) (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295) := by simp only [q11EdgeS005G019082P03LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1202276194278243053641 : Int) * (79463887512471032221381990170883881753601003140432279872433661490613088076956198253920805652805315429 : Int) * (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) = (95537540261048074870029372037628311448934038517410474021487056358892154171096370625206532804441577322767042629041171926989 : Int) * 4684408329310378583666761 * 238354950832285714996885934435603795839453318373468995247449615018048322156811436002410167383213737295 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH1) = N3.frac (95537540261048074870029372037628311448934038517410474021487056358892154171096370625206532804441577322767042629041171926989) (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 + (95537540261048074870029372037628311448934038517410474021487056358892154171096370625206532804441577322767042629041171926989 : Int) * 1) * (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) = (1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484 : Int) * 1 * 1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH1)) = N3.frac (1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484) (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484 : Int) * 1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 = (1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484 : Int) * 1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G019082P03LogY ^ 2) * q11EdgeS005G019082P03LogH1)) = q11EdgeS005G019082P03LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 0 5 q11EdgeS005G019082P03LogH1 q11EdgeS005G019082P03LogH0 q11EdgeS005G019082P03LogH1_exact hBridge32
theorem q11EdgeS005G019082P03LogP0_exact : (q11EdgeS005G019082P03LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P03LogP0 := by
  have hBridge1 : q11EdgeS005G019082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P03LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G019082P03LogP1_exact : (q11EdgeS005G019082P03LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P03LogP1 := by
  have hBridge1 : q11EdgeS005G019082P03LogP1 = N3.frac (1202276194278243053641) (4684408329310378583666761) := by simp only [q11EdgeS005G019082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P03LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P03LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge10 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (1202276194278243053641 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 1 * 4684408329310378583666761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogP0 * (q11EdgeS005G019082P03LogY ^ 2)) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1202276194278243053641 : Int) * 4684408329310378583666761 = (1202276194278243053641 : Int) * 4684408329310378583666761 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P03LogP0 * (q11EdgeS005G019082P03LogY ^ 2)) = q11EdgeS005G019082P03LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 0 q11EdgeS005G019082P03LogP0 q11EdgeS005G019082P03LogP1 q11EdgeS005G019082P03LogP0_exact hBridge19
theorem q11EdgeS005G019082P03LogP2_exact : (q11EdgeS005G019082P03LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P03LogP2 := by
  have hBridge1 : q11EdgeS005G019082P03LogP2 = N3.frac (1445468047328175635154297841607468403356881) (21943681395712452286039932042903722558203896231121) := by simp only [q11EdgeS005G019082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P03LogP1 = N3.frac (1202276194278243053641) (4684408329310378583666761) := by simp only [q11EdgeS005G019082P03LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge10 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge9.trans hBridge8
  have hInt11 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (21943681395712452286039932042903722558203896231121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1202276194278243053641 : Int) * (1202276194278243053641 : Int) * (21943681395712452286039932042903722558203896231121 : Int) = (1445468047328175635154297841607468403356881 : Int) * 4684408329310378583666761 * 4684408329310378583666761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogP1 * (q11EdgeS005G019082P03LogY ^ 2)) = N3.frac (1445468047328175635154297841607468403356881) (21943681395712452286039932042903722558203896231121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (21943681395712452286039932042903722558203896231121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (21943681395712452286039932042903722558203896231121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1445468047328175635154297841607468403356881 : Int) * 21943681395712452286039932042903722558203896231121 = (1445468047328175635154297841607468403356881 : Int) * 21943681395712452286039932042903722558203896231121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P03LogP1 * (q11EdgeS005G019082P03LogY ^ 2)) = q11EdgeS005G019082P03LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 1 q11EdgeS005G019082P03LogP1 q11EdgeS005G019082P03LogP2 q11EdgeS005G019082P03LogP1_exact hBridge19
theorem q11EdgeS005G019082P03LogP3_exact : (q11EdgeS005G019082P03LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P03LogP3 := by
  have hBridge1 : q11EdgeS005G019082P03LogP3 = N3.frac (1737851822892522315025926911733148493617245065012355264549453721) (102793163905808605129776432255454998484340542527213910700733964536501469081) := by simp only [q11EdgeS005G019082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P03LogP2 = N3.frac (1445468047328175635154297841607468403356881) (21943681395712452286039932042903722558203896231121) := by simp only [q11EdgeS005G019082P03LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge10 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge9.trans hBridge8
  have hInt11 : (21943681395712452286039932042903722558203896231121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (102793163905808605129776432255454998484340542527213910700733964536501469081 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1445468047328175635154297841607468403356881 : Int) * (1202276194278243053641 : Int) * (102793163905808605129776432255454998484340542527213910700733964536501469081 : Int) = (1737851822892522315025926911733148493617245065012355264549453721 : Int) * 21943681395712452286039932042903722558203896231121 * 4684408329310378583666761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogP2 * (q11EdgeS005G019082P03LogY ^ 2)) = N3.frac (1737851822892522315025926911733148493617245065012355264549453721) (102793163905808605129776432255454998484340542527213910700733964536501469081) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (102793163905808605129776432255454998484340542527213910700733964536501469081 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (102793163905808605129776432255454998484340542527213910700733964536501469081 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1737851822892522315025926911733148493617245065012355264549453721 : Int) * 102793163905808605129776432255454998484340542527213910700733964536501469081 = (1737851822892522315025926911733148493617245065012355264549453721 : Int) * 102793163905808605129776432255454998484340542527213910700733964536501469081 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P03LogP2 * (q11EdgeS005G019082P03LogY ^ 2)) = q11EdgeS005G019082P03LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 2 q11EdgeS005G019082P03LogP2 q11EdgeS005G019082P03LogP3 q11EdgeS005G019082P03LogP2_exact hBridge19
theorem q11EdgeS005G019082P03LogP4_exact : (q11EdgeS005G019082P03LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P03LogP4 := by
  have hBridge1 : q11EdgeS005G019082P03LogP4 = N3.frac (2089377875846728997946634137038252196550086598115698515185255642664800271389450048161) (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641) := by simp only [q11EdgeS005G019082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P03LogP3 = N3.frac (1737851822892522315025926911733148493617245065012355264549453721) (102793163905808605129776432255454998484340542527213910700733964536501469081) := by simp only [q11EdgeS005G019082P03LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge10 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge9.trans hBridge8
  have hInt11 : (102793163905808605129776432255454998484340542527213910700733964536501469081 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1737851822892522315025926911733148493617245065012355264549453721 : Int) * (1202276194278243053641 : Int) * (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 : Int) = (2089377875846728997946634137038252196550086598115698515185255642664800271389450048161 : Int) * 102793163905808605129776432255454998484340542527213910700733964536501469081 * 4684408329310378583666761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogP3 * (q11EdgeS005G019082P03LogY ^ 2)) = N3.frac (2089377875846728997946634137038252196550086598115698515185255642664800271389450048161) (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2089377875846728997946634137038252196550086598115698515185255642664800271389450048161 : Int) * 481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 = (2089377875846728997946634137038252196550086598115698515185255642664800271389450048161 : Int) * 481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P03LogP3 * (q11EdgeS005G019082P03LogY ^ 2)) = q11EdgeS005G019082P03LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 3 q11EdgeS005G019082P03LogP3 q11EdgeS005G019082P03LogP4 q11EdgeS005G019082P03LogP3_exact hBridge19
theorem q11EdgeS005G019082P03LogP5_exact : (q11EdgeS005G019082P03LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P03LogP5 := by
  have hBridge1 : q11EdgeS005G019082P03LogP5 = N3.frac (2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201) (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801) := by simp only [q11EdgeS005G019082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P03LogP4 = N3.frac (2089377875846728997946634137038252196550086598115698515185255642664800271389450048161) (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641) := by simp only [q11EdgeS005G019082P03LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge10 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge9.trans hBridge8
  have hInt11 : (481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2089377875846728997946634137038252196550086598115698515185255642664800271389450048161 : Int) * (1202276194278243053641 : Int) * (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 : Int) = (2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201 : Int) * 481525153196536797973506938253745042099905693683775747974645686905148125569316032328101348248916641 * 4684408329310378583666761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogP4 * (q11EdgeS005G019082P03LogY ^ 2)) = N3.frac (2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201) (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201 : Int) * 2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 = (2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201 : Int) * 2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P03LogP4 * (q11EdgeS005G019082P03LogY ^ 2)) = q11EdgeS005G019082P03LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 4 q11EdgeS005G019082P03LogP4 q11EdgeS005G019082P03LogP5 q11EdgeS005G019082P03LogP4_exact hBridge19
theorem q11EdgeS005G019082P03LogP6_exact : (q11EdgeS005G019082P03LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P03LogP6 := by
  have hBridge1 : q11EdgeS005G019082P03LogP6 = N3.frac (3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841) (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561) := by simp only [q11EdgeS005G019082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G019082P03LogP5 = N3.frac (2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201) (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801) := by simp only [q11EdgeS005G019082P03LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge8 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge10 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge9.trans hBridge8
  have hInt11 : (2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2512009280982164747386253160258879784327714196346521402951081870464935226890555045750889886585951156404201 : Int) * (1202276194278243053641 : Int) * (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 : Int) = (3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841 : Int) * 2255660438406313045431147427427982417644733221874051177635412723534825762119646152136865064239255692908108350378495611469801 * 4684408329310378583666761 := by decide +kernel
  have hBridge15 : (q11EdgeS005G019082P03LogP5 * (q11EdgeS005G019082P03LogY ^ 2)) = N3.frac (3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841) (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841 : Int) * 10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 = (3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841 : Int) * 10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 := by decide +kernel
  have hBridge19 : (q11EdgeS005G019082P03LogP5 * (q11EdgeS005G019082P03LogY ^ 2)) = q11EdgeS005G019082P03LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03LogY ^ 2) 5 q11EdgeS005G019082P03LogP5 q11EdgeS005G019082P03LogP6 q11EdgeS005G019082P03LogP5_exact hBridge19
def q11EdgeS005G019082P03LogPositive : QI := ⟨((-8808089955 : Rat) / 274877906944), ((-17616179909 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082P03LogPositive_exact : logPos q11EdgeS005G019082P03LogArgument q11EdgeS005G019082P03LogK = q11EdgeS005G019082P03LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G019082P03LogArgument q11EdgeS005G019082P03LogK q11EdgeS005G019082P03LogDown q11EdgeS005G019082P03LogUp q11EdgeS005G019082P03LogY q11EdgeS005G019082P03LogH0 q11EdgeS005G019082P03LogP6 q11EdgeS005G019082P03LogPositive
    q11EdgeS005G019082P03LogDown_exact q11EdgeS005G019082P03LogUp_exact q11EdgeS005G019082P03LogY_exact q11EdgeS005G019082P03LogH0_exact q11EdgeS005G019082P03LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P03LogDown = N3.frac (1064837773155) (1099511627776) := by simp only [q11EdgeS005G019082P03LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P03LogUp = N3.frac (266209443289) (274877906944) := by simp only [q11EdgeS005G019082P03LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P03LogY = N3.frac (-34673854621) (2164349400931) := by simp only [q11EdgeS005G019082P03LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G019082P03LogH0 = N3.frac (1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484) (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495) := by simp only [q11EdgeS005G019082P03LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P03LogP6 = N3.frac (3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841) (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561) := by simp only [q11EdgeS005G019082P03LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (1099511627776 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 1099511627776 < (1064837773155 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G019082P03LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (2164349400931 : Int) := by decide +kernel
  have hInt14 : 0 < (1 : Int) := by decide +kernel
  have hInt15 : (-34673854621 : Int) * 1 < (0 : Int) * 2164349400931 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P03LogY < (0 : Rat) := by simpa only [hBridge6, hBridge1] using N3.lt hInt13 hInt14 hInt15
  have hBridge17 : (-q11EdgeS005G019082P03LogY) = N3.frac (34673854621) (2164349400931) := (congrArg (fun a : Rat => -a) hBridge6).trans (N3.neg (-34673854621) (2164349400931))
  have hInt18 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (-34673854621 : Int) * (1116647454551386005563288005948888925045591878866172743403550785206097644403395941678373413331236009566836400479984368849478484 : Int) * (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 : Int) = (-38718471502024463130955345533024757743507818604703916019447456661426627244773905160457314473598820713960650533133912625839257985883474564 : Int) * 2164349400931 * 1116551917011124957488417976576851296734142944827655332929529298149738752249224845307748206798431567989513633437355327677551495 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0) = N3.frac (-38718471502024463130955345533024757743507818604703916019447456661426627244773905160457314473598820713960650533133912625839257985883474564) (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (2 : Int) * (-38718471502024463130955345533024757743507818604703916019447456661426627244773905160457314473598820713960650533133912625839257985883474564 : Int) * (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 : Int) = (-77436943004048926261910691066049515487015637209407832038894913322853254489547810320914628947197641427921301066267825251678515971766949128 : Int) * 1 * 2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 := by decide +kernel
  have hBridge27 : ((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) = N3.frac (-77436943004048926261910691066049515487015637209407832038894913322853254489547810320914628947197641427921301066267825251678515971766949128) (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge22).trans (N3.mul hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (22869456279106202383773062793332962962250978790469321740425605019287186882911316157449992735992405217821471284741259073323222907162061147173675299495495868026291 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (34673854621 : Int) * (3020128958330862747483526204407810494420982329980531149736529440350055783625260560898174978188777074028360717859374079520745841 : Int) * (22869456279106202383773062793332962962250978790469321740425605019287186882911316157449992735992405217821471284741259073323222907162061147173675299495495868026291 : Int) = (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261 : Int) * 2164349400931 * 10566434545766433008304719035938129739954454674726605805077098464213037050639318523758126664009789405365121430184207328919131949738960494071198984561 := by decide +kernel
  have hBridge32 : ((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) = N3.frac (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261) (22869456279106202383773062793332962962250978790469321740425605019287186882911316157449992735992405217821471284741259073323222907162061147173675299495495868026291) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge8).trans (N3.mul hInt28 hInt29 hInt30 hInt31)
  have hInt33 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (2164349400931 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (-34673854621 : Int) * (-34673854621 : Int) * (4684408329310378583666761 : Int) = (1202276194278243053641 : Int) * 2164349400931 * 2164349400931 := by decide +kernel
  have hBridge37 : (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) = N3.frac (1202276194278243053641) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt33 hInt34 hInt35 hInt36)
  have hBridge38 : (q11EdgeS005G019082P03LogY ^ 2) = (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogY) := pow_two q11EdgeS005G019082P03LogY
  have hBridge39 : (q11EdgeS005G019082P03LogY ^ 2) = N3.frac (1202276194278243053641) (4684408329310378583666761) := hBridge38.trans hBridge37
  have hInt40 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((1 : Int) * 4684408329310378583666761 - (1202276194278243053641 : Int) * 1) * (4684408329310378583666761 : Int) = (4683206053116100340613120 : Int) * 1 * 4684408329310378583666761 := by decide +kernel
  have hBridge44 : ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2)) = N3.frac (4683206053116100340613120) (4684408329310378583666761) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge39).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (22869456279106202383773062793332962962250978790469321740425605019287186882911316157449992735992405217821471284741259073323222907162061147173675299495495868026291 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (4684408329310378583666761 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (22863586721858509536626160203395318099758595050875678535327046794789149958983566822822369513558352701315030708777138099944796855936074800243471993971510314270720 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (4683206053116100340613120 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261 : Int) * 4684408329310378583666761 * (22863586721858509536626160203395318099758595050875678535327046794789149958983566822822369513558352701315030708777138099944796855936074800243471993971510314270720 : Int) = (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261 : Int) * 22869456279106202383773062793332962962250978790469321740425605019287186882911316157449992735992405217821471284741259073323222907162061147173675299495495868026291 * (4683206053116100340613120 : Int) := by decide +kernel
  have hBridge50 : (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))) = N3.frac (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261) (22863586721858509536626160203395318099758595050875678535327046794789149958983566822822369513558352701315030708777138099944796855936074800243471993971510314270720) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge32 hBridge44).trans (N3.div hInt45 hInt48 hInt46 hInt47 hInt49)
  have hInt51 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (22863586721858509536626160203395318099758595050875678535327046794789149958983566822822369513558352701315030708777138099944796855936074800243471993971510314270720 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2 : Int) * (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261 : Int) * (11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 : Int) = (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261 : Int) * 1 * 22863586721858509536626160203395318099758595050875678535327046794789149958983566822822369513558352701315030708777138099944796855936074800243471993971510314270720 := by decide +kernel
  have hBridge55 : ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2)))) = N3.frac (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261) (11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge50).trans (N3.mul hInt51 hInt52 hInt53 hInt54)
  have hInt56 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge57 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt56
  have hBridge58 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge57, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge60 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge61 : (q11EdgeS005G019082P03LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G019082P03LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge62 : (q11EdgeS005G019082P03LogK : Rat) = N3.frac (0) (1) := hBridge61.trans hBridge60
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : 0 < (1 : Int) := by decide +kernel
  have hInt65 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge66 : (0 : Rat) ≤ (q11EdgeS005G019082P03LogK : Rat) := by simpa only [hBridge1, hBridge62] using N3.le hInt63 hInt64 hInt65
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt70 : ((266209443289 : Int) * 1099511627776 - (1064837773155 : Int) * 274877906944) * (1099511627776 : Int) = (1 : Int) * 274877906944 * 1099511627776 := by decide +kernel
  have hBridge71 : (q11EdgeS005G019082P03LogUp - q11EdgeS005G019082P03LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt67 hInt68 hInt69 hInt70)
  have hInt72 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1064837773155 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1064837773155 : Int) ≠ 0 := by decide +kernel
  have hInt76 : (1 : Int) * 1099511627776 * (1064837773155 : Int) = (1 : Int) * 1099511627776 * (1064837773155 : Int) := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P03LogUp - q11EdgeS005G019082P03LogDown) / q11EdgeS005G019082P03LogDown) = N3.frac (1) (1064837773155) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge71 hBridge4).trans (N3.div hInt72 hInt75 hInt73 hInt74 hInt76)
  have hInt78 : (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 : Int) ≠ 0 := by decide +kernel
  have hInt80 : (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 : Int) ≠ 0 := by decide +kernel
  have hInt81 : ((-77436943004048926261910691066049515487015637209407832038894913322853254489547810320914628947197641427921301066267825251678515971766949128 : Int) * 11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 - (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261 : Int) * 2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845) * (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 : Int) = (-2417687734742455936245622161823565398768809200886912580652423893659069096906124236939194559208300124067525172215203719495115268830567511058154540969540910045385 : Int) * 2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 * 11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 := by decide +kernel
  have hBridge82 : (((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) = N3.frac (-2417687734742455936245622161823565398768809200886912580652423893659069096906124236939194559208300124067525172215203719495115268830567511058154540969540910045385) (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge27 hBridge55).trans (N3.sub hInt78 hInt79 hInt80 hInt81)
  have hInt83 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt86 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge87 : ((q11EdgeS005G019082P03LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge58).trans (N3.mul hInt83 hInt84 hInt85 hInt86)
  have hInt88 : (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt90 : (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 : Int) ≠ 0 := by decide +kernel
  have hInt91 : ((-2417687734742455936245622161823565398768809200886912580652423893659069096906124236939194559208300124067525172215203719495115268830567511058154540969540910045385 : Int) * 1 + (0 : Int) * 75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376) * (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 : Int) = (-2417687734742455936245622161823565398768809200886912580652423893659069096906124236939194559208300124067525172215203719495115268830567511058154540969540910045385 : Int) * 75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 * 1 := by decide +kernel
  have hBridge92 : ((((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) + ((q11EdgeS005G019082P03LogK : Rat) * L2.lo)) = N3.frac (-2417687734742455936245622161823565398768809200886912580652423893659069096906124236939194559208300124067525172215203719495115268830567511058154540969540910045385) (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge82 hBridge87).trans (N3.add hInt88 hInt89 hInt90 hInt91)
  have hInt93 : (2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 : Int) ≠ 0 := by decide +kernel
  have hInt95 : (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) ≠ 0 := by decide +kernel
  have hInt96 : ((-77436943004048926261910691066049515487015637209407832038894913322853254489547810320914628947197641427921301066267825251678515971766949128 : Int) * 11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 + (104719512437836501723748421204080350480471272881754786846326404267784325590662517031828236377937502158637134362003135155358034644324381261 : Int) * 2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845) * (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) = (-12088438673712279681221199321296929784730278608635093600130408364285149668598763642014299030552516894213525197475074722333106293284945348370519074561179141063699 : Int) * 2416608472691387929802440289975039294168812799411456004867374093690199955164765222750945977716774865648502828620197133775889781740153441845 * 11431793360929254768313080101697659049879297525437839267663523397394574979491783411411184756779176350657515354388569049972398427968037400121735996985755157135360 := by decide +kernel
  have hBridge97 : (((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) = N3.frac (-12088438673712279681221199321296929784730278608635093600130408364285149668598763642014299030552516894213525197475074722333106293284945348370519074561179141063699) (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge27 hBridge55).trans (N3.add hInt93 hInt94 hInt95 hInt96)
  have hInt98 : (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (1064837773155 : Int) ≠ 0 := by decide +kernel
  have hInt100 : (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) ≠ 0 := by decide +kernel
  have hInt101 : ((-12088438673712279681221199321296929784730278608635093600130408364285149668598763642014299030552516894213525197475074722333106293284945348370519074561179141063699 : Int) * 1064837773155 + (1 : Int) * 377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880) * (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) = (-12088438673358001132487041829777761792019945154136278471328499915392624832765691044232681266772814515466430403284393515539301851867886921290001544867445154038803 : Int) * 377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 * 1064837773155 := by decide +kernel
  have hBridge102 : ((((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) + ((q11EdgeS005G019082P03LogUp - q11EdgeS005G019082P03LogDown) / q11EdgeS005G019082P03LogDown)) = N3.frac (-12088438673358001132487041829777761792019945154136278471328499915392624832765691044232681266772814515466430403284393515539301851867886921290001544867445154038803) (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge97 hBridge77).trans (N3.add hInt98 hInt99 hInt100 hInt101)
  have hInt103 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt106 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge107 : ((q11EdgeS005G019082P03LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge62 hBridge59).trans (N3.mul hInt103 hInt104 hInt105 hInt106)
  have hInt108 : (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt110 : (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) ≠ 0 := by decide +kernel
  have hInt111 : ((-12088438673358001132487041829777761792019945154136278471328499915392624832765691044232681266772814515466430403284393515539301851867886921290001544867445154038803 : Int) * 1 + (0 : Int) * 377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880) * (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Int) = (-12088438673358001132487041829777761792019945154136278471328499915392624832765691044232681266772814515466430403284393515539301851867886921290001544867445154038803 : Int) * 377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 * 1 := by decide +kernel
  have hBridge112 : (((((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) + ((q11EdgeS005G019082P03LogUp - q11EdgeS005G019082P03LogDown) / q11EdgeS005G019082P03LogDown)) + ((q11EdgeS005G019082P03LogK : Rat) * L2.hi)) = N3.frac (-12088438673358001132487041829777761792019945154136278471328499915392624832765691044232681266772814515466430403284393515539301851867886921290001544867445154038803) (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge102 hBridge107).trans (N3.add hInt108 hInt109 hInt110 hInt111)
  have hInt113 : 0 < (75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 : Nat) := by decide +kernel
  have hInt114 : (-35232359820 : Int) * 75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 ≤ (-2417687734742455936245622161823565398768809200886912580652423893659069096906124236939194559208300124067525172215203719495115268830567511058154540969540910045385 : Int) * 1099511627776 := by decide +kernel
  have hInt115 : (-2417687734742455936245622161823565398768809200886912580652423893659069096906124236939194559208300124067525172215203719495115268830567511058154540969540910045385 : Int) * 1099511627776 < ((-35232359820 : Int)+1) * 75449836182133081470866328671204549729203363667889739166579254422804194864645770515313819394742563914339601338964555729817829624589046840803457580105984037093376 := by decide +kernel
  have hBridge116 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) + ((q11EdgeS005G019082P03LogK : Rat) * L2.lo))) = N3.frac (-35232359820) 1099511627776 := root129_rdn_cert (-35232359820 : Int) hInt113 hBridge92 hInt114 hInt115
  have hInt117 : 0 < (377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 : Nat) := by decide +kernel
  have hInt118 : ((-35232359818 : Int)-1) * 377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 < (-12088438673358001132487041829777761792019945154136278471328499915392624832765691044232681266772814515466430403284393515539301851867886921290001544867445154038803 : Int) * 1099511627776 := by decide +kernel
  have hInt119 : (-12088438673358001132487041829777761792019945154136278471328499915392624832765691044232681266772814515466430403284393515539301851867886921290001544867445154038803 : Int) * 1099511627776 ≤ (-35232359818 : Int) * 377249180910665407354331643356022748646016818339448695832896272114020974323228852576569096973712819571698006694822778649089148122945234204017287900529920185466880 := by decide +kernel
  have hBridge120 : (rup (((((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) + ((q11EdgeS005G019082P03LogUp - q11EdgeS005G019082P03LogDown) / q11EdgeS005G019082P03LogDown)) + ((q11EdgeS005G019082P03LogK : Rat) * L2.hi))) = N3.frac (-35232359818) 1099511627776 := root129_rup_cert (-35232359818 : Int) hInt117 hBridge112 hInt118 hInt119
  have hBridge121 : q11EdgeS005G019082P03LogPositive.lo = N3.frac (-8808089955) (274877906944) := by simp only [q11EdgeS005G019082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge122 : q11EdgeS005G019082P03LogPositive.hi = N3.frac (-17616179909) (549755813888) := by simp only [q11EdgeS005G019082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt123 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt125 : (-35232359820 : Int) * 274877906944 = (-8808089955 : Int) * 1099511627776 := by decide +kernel
  have hBridge126 : (rdn ((((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) - ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) + ((q11EdgeS005G019082P03LogK : Rat) * L2.lo))) = q11EdgeS005G019082P03LogPositive.lo := by simpa only [hBridge116, hBridge121] using N3.eq hInt123 hInt124 hInt125
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt129 : (-35232359818 : Int) * 549755813888 = (-17616179909 : Int) * 1099511627776 := by decide +kernel
  have hBridge130 : (rup (((((2 : Rat) * (q11EdgeS005G019082P03LogY * q11EdgeS005G019082P03LogH0)) + ((2 : Rat) * (((-q11EdgeS005G019082P03LogY) * q11EdgeS005G019082P03LogP6) / ((1 : Rat) - (q11EdgeS005G019082P03LogY ^ 2))))) + ((q11EdgeS005G019082P03LogUp - q11EdgeS005G019082P03LogDown) / q11EdgeS005G019082P03LogDown)) + ((q11EdgeS005G019082P03LogK : Rat) * L2.hi))) = q11EdgeS005G019082P03LogPositive.hi := by simpa only [hBridge120, hBridge122] using N3.eq hInt127 hInt128 hInt129
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge66, abs_of_neg hBridge16]
  exact ⟨hBridge126, hBridge130⟩
def q11EdgeS005G019082P03LogValue : QI := ⟨((-8808089955 : Rat) / 274877906944), ((-17616179909 : Rat) / 549755813888)⟩
theorem q11EdgeS005G019082P03LogValue_exact : logI q11EdgeS005G019082P03LogArgument = q11EdgeS005G019082P03LogValue := by
  refine q11LogI082_exact q11EdgeS005G019082P03LogArgument q11EdgeS005G019082P03LogK q11EdgeS005G019082P03LogPositive q11EdgeS005G019082P03LogValue q11EdgeS005G019082P03LogK_exact q11EdgeS005G019082P03LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P03LogArgument = N3.frac (6834289000145677127507564151736095368001) (7056831014714806782085052708835376562500) := by simp only [q11EdgeS005G019082P03LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (7056831014714806782085052708835376562500 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 7056831014714806782085052708835376562500 < (6834289000145677127507564151736095368001 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G019082P03LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P03LogPositive.lo = N3.frac (-8808089955) (274877906944) := by simp only [q11EdgeS005G019082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G019082P03LogPositive.hi = N3.frac (-17616179909) (549755813888) := by simp only [q11EdgeS005G019082P03LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G019082P03LogValue.lo = N3.frac (-8808089955) (274877906944) := by simp only [q11EdgeS005G019082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G019082P03LogValue.hi = N3.frac (-17616179909) (549755813888) := by simp only [q11EdgeS005G019082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (-8808089955 : Int) * 274877906944 = (-8808089955 : Int) * 274877906944 := by decide +kernel
  have hBridge16 : q11EdgeS005G019082P03LogPositive.lo = q11EdgeS005G019082P03LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (-17616179909 : Int) * 549755813888 = (-17616179909 : Int) * 549755813888 := by decide +kernel
  have hBridge20 : q11EdgeS005G019082P03LogPositive.hi = q11EdgeS005G019082P03LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G019082P03AtanMagnitude : Rat := ((5062346892143699083 : Rat) / 27087600270312500000)
def q11EdgeS005G019082P03AtanReduced : Rat := ((5062346892143699083 : Rat) / 27087600270312500000)
def q11EdgeS005G019082P03AtanRatio : Rat := ((-402247805984570804 : Rat) / 6671338116081982299)
def q11EdgeS005G019082P03AtanDown : Rat := ((-8286870869 : Rat) / 137438953472)
def q11EdgeS005G019082P03AtanUp : Rat := ((-66294966951 : Rat) / 1099511627776)
def q11EdgeS005G019082P03AtanIndex : Nat := 1
theorem q11EdgeS005G019082P03AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G019082P03AtanArgument = q11EdgeS005G019082P03AtanMagnitude := by
  have hBridge1 : q11EdgeS005G019082P03AtanArgument = N3.frac (-5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (27087600270312500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (-5062346892143699083 : Int) * 1 < (0 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P03AtanArgument < (0 : Rat) := by simpa only [hBridge1, hBridge2] using N3.lt hInt3 hInt4 hInt5
  have hBridge7 : (-q11EdgeS005G019082P03AtanArgument) = N3.frac (5062346892143699083) (27087600270312500000) := (congrArg (fun a : Rat => -a) hBridge1).trans (N3.neg (-5062346892143699083) (27087600270312500000))
  have hBridge8 : q11EdgeS005G019082P03AtanMagnitude = N3.frac (5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (5062346892143699083 : Int) * 27087600270312500000 = (5062346892143699083 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge12 : (-q11EdgeS005G019082P03AtanArgument) = q11EdgeS005G019082P03AtanMagnitude := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  simp only [q11AtanMagnitude082, if_pos hBridge6]; exact hBridge12
theorem q11EdgeS005G019082P03AtanReduced_exact : q11AtanPArg082 q11EdgeS005G019082P03AtanMagnitude = q11EdgeS005G019082P03AtanReduced := by
  have hBridge1 : q11EdgeS005G019082P03AtanMagnitude = N3.frac (5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (27087600270312500000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (5062346892143699083 : Int) * 1 ≤ (1 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge6 : q11EdgeS005G019082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G019082P03AtanReduced = N3.frac (5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (5062346892143699083 : Int) * 27087600270312500000 = (5062346892143699083 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P03AtanMagnitude = q11EdgeS005G019082P03AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G019082P03AtanIndex_exact : atIdx q11EdgeS005G019082P03AtanReduced = q11EdgeS005G019082P03AtanIndex := by
  have hBridge1 : q11EdgeS005G019082P03AtanReduced = N3.frac (5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (27087600270312500000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 27087600270312500000 ≤ (5062346892143699083 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G019082P03AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (27087600270312500000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (5062346892143699083 : Int) * 8 < (3 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge25 : q11EdgeS005G019082P03AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G019082P03AtanIndex]
theorem q11EdgeS005G019082P03AtanRatio_exact : (q11EdgeS005G019082P03AtanReduced - (q11EdgeS005G019082P03AtanIndex : Rat) / 4) / (1 + q11EdgeS005G019082P03AtanReduced * ((q11EdgeS005G019082P03AtanIndex : Rat) / 4)) = q11EdgeS005G019082P03AtanRatio := by
  have hBridge1 : q11EdgeS005G019082P03AtanReduced = N3.frac (5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G019082P03AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G019082P03AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G019082P03AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((5062346892143699083 : Int) * 4 - (1 : Int) * 27087600270312500000) * (27087600270312500000 : Int) = (-1709553175434425917 : Int) * 27087600270312500000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G019082P03AtanReduced - ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (-1709553175434425917) (27087600270312500000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (5062346892143699083 : Int) * (1 : Int) * (108350401081250000000 : Int) = (5062346892143699083 : Int) * 27087600270312500000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G019082P03AtanReduced * ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat))) = N3.frac (5062346892143699083) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 108350401081250000000 + (5062346892143699083 : Int) * 1) * (108350401081250000000 : Int) = (113412747973393699083 : Int) * 1 * 108350401081250000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G019082P03AtanReduced * ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat)))) = N3.frac (113412747973393699083) (108350401081250000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (27087600270312500000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (108350401081250000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (6671338116081982299 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (113412747973393699083 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-1709553175434425917 : Int) * 108350401081250000000 * (6671338116081982299 : Int) = (-402247805984570804 : Int) * 27087600270312500000 * (113412747973393699083 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G019082P03AtanReduced - ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P03AtanReduced * ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-402247805984570804) (6671338116081982299) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G019082P03AtanRatio = N3.frac (-402247805984570804) (6671338116081982299) := by simp only [q11EdgeS005G019082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (6671338116081982299 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (6671338116081982299 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-402247805984570804 : Int) * 6671338116081982299 = (-402247805984570804 : Int) * 6671338116081982299 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G019082P03AtanReduced - ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G019082P03AtanReduced * ((q11EdgeS005G019082P03AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G019082P03AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G019082P03AtanDown_exact : rdn q11EdgeS005G019082P03AtanRatio = q11EdgeS005G019082P03AtanDown := by
  have hBridge1 : q11EdgeS005G019082P03AtanRatio = N3.frac (-402247805984570804) (6671338116081982299) := by simp only [q11EdgeS005G019082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6671338116081982299 : Nat) := by decide +kernel
  have hInt3 : (-66294966952 : Int) * 6671338116081982299 ≤ (-402247805984570804 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-402247805984570804 : Int) * 1099511627776 < ((-66294966952 : Int)+1) * 6671338116081982299 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G019082P03AtanRatio) = N3.frac (-66294966952) 1099511627776 := root129_rdn_cert (-66294966952 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-66294966952 : Int) * 137438953472 = (-8286870869 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G019082P03AtanRatio) = q11EdgeS005G019082P03AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G019082P03AtanUp_exact : rup q11EdgeS005G019082P03AtanRatio = q11EdgeS005G019082P03AtanUp := by
  have hBridge1 : q11EdgeS005G019082P03AtanRatio = N3.frac (-402247805984570804) (6671338116081982299) := by simp only [q11EdgeS005G019082P03AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (6671338116081982299 : Nat) := by decide +kernel
  have hInt3 : ((-66294966951 : Int)-1) * 6671338116081982299 < (-402247805984570804 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-402247805984570804 : Int) * 1099511627776 ≤ (-66294966951 : Int) * 6671338116081982299 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G019082P03AtanRatio) = N3.frac (-66294966951) 1099511627776 := root129_rup_cert (-66294966951 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G019082P03AtanUp = N3.frac (-66294966951) (1099511627776) := by simp only [q11EdgeS005G019082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-66294966951 : Int) * 1099511627776 = (-66294966951 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G019082P03AtanRatio) = q11EdgeS005G019082P03AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G019082P03AtanH0 : Rat := ((8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997 : Rat) / (3465 * 2 ^ 370))
def q11EdgeS005G019082P03AtanH1 : Rat := ((146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883 : Rat) / (3465 * 2 ^ 296))
def q11EdgeS005G019082P03AtanH2 : Rat := ((4658715934346681687708211277573837383563704157825956730082162345852877 : Rat) / (3465 * 2 ^ 222))
def q11EdgeS005G019082P03AtanH3 : Rat := ((35224794501669349092569055173910219581996024719 : Rat) / (693 * 2 ^ 148))
def q11EdgeS005G019082P03AtanH4 : Rat := ((207166075187069062066175 : Rat) / (99 * 2 ^ 74))
def q11EdgeS005G019082P03AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G019082P03AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G019082P03AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G019082P03AtanP1 : Rat := ((68672228799480815161 : Rat) / (1 * 2 ^ 74))
def q11EdgeS005G019082P03AtanP2 : Rat := ((4715875008288242279893671226497047455921 : Rat) / (1 * 2 ^ 148))
def q11EdgeS005G019082P03AtanP3 : Rat := ((323849647558923659387769575404302276784617024607422296018281 : Rat) / (1 * 2 ^ 222))
def q11EdgeS005G019082P03AtanP4 : Rat := ((22239477093797629192082093680730568470138767596736379262791258231729538437958241 : Rat) / (1 * 2 ^ 296))
def q11EdgeS005G019082P03AtanP5 : Rat := ((1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801 : Rat) / (1 * 2 ^ 370))
def q11EdgeS005G019082P03AtanP6 : Rat := ((104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961 : Rat) / (1 * 2 ^ 444))
theorem q11EdgeS005G019082P03AtanH6_exact : hsum (-q11EdgeS005G019082P03AtanDown ^ 2) 6 0 = q11EdgeS005G019082P03AtanH6 := by
  have hBridge1 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge8 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (-68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G019082P03AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G019082P03AtanH5_exact : hsum (-q11EdgeS005G019082P03AtanDown ^ 2) 5 1 = q11EdgeS005G019082P03AtanH5 := by
  have hBridge1 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge8 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (-68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P03AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G019082P03AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-68672228799480815161 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH6)) = q11EdgeS005G019082P03AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P03AtanDown ^ 2) 5 0 q11EdgeS005G019082P03AtanH6 q11EdgeS005G019082P03AtanH5 q11EdgeS005G019082P03AtanH6_exact hBridge33
private theorem root158SharedFracBridge_3d3e794ec57d1aa6 : q11EdgeS005G019082P03AtanH4 = N3.frac (207166075187069062066175) (((99 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanH4_exact : hsum (-q11EdgeS005G019082P03AtanDown ^ 2) 4 2 = q11EdgeS005G019082P03AtanH4 := by
  have hBridge1 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge8 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (-68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P03AtanH4 = N3.frac (207166075187069062066175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3d3e794ec57d1aa6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P03AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G019082P03AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-68672228799480815161 : Int) * (1 : Int) * (((11 * 2 ^ 74 : Nat) : Int) : Int) = (-68672228799480815161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH5) = N3.frac (-68672228799480815161) (((11 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 74 : Nat) : Int) + (-68672228799480815161 : Int) * 9) * (((99 * 2 ^ 74 : Nat) : Int) : Int) = (207166075187069062066175 : Int) * 9 * ((11 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH5)) = N3.frac (207166075187069062066175) (((99 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (207166075187069062066175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) = (207166075187069062066175 : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH5)) = q11EdgeS005G019082P03AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P03AtanDown ^ 2) 4 1 q11EdgeS005G019082P03AtanH5 q11EdgeS005G019082P03AtanH4 q11EdgeS005G019082P03AtanH5_exact hBridge33
private theorem root158SharedFracBridge_9efdb0bba9606549 : q11EdgeS005G019082P03AtanH3 = N3.frac (35224794501669349092569055173910219581996024719) (((693 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanH3_exact : hsum (-q11EdgeS005G019082P03AtanDown ^ 2) 3 3 = q11EdgeS005G019082P03AtanH3 := by
  have hBridge1 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge8 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (-68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P03AtanH3 = N3.frac (35224794501669349092569055173910219581996024719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9efdb0bba9606549
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P03AtanH4 = N3.frac (207166075187069062066175) (((99 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_3d3e794ec57d1aa6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-68672228799480815161 : Int) * (207166075187069062066175 : Int) * (((99 * 2 ^ 148 : Nat) : Int) : Int) = (-14226556114736851946217509994969291925279175 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((99 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH4) = N3.frac (-14226556114736851946217509994969291925279175) (((99 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 148 : Nat) : Int) + (-14226556114736851946217509994969291925279175 : Int) * 7) * (((693 * 2 ^ 148 : Nat) : Int) : Int) = (35224794501669349092569055173910219581996024719 : Int) * 7 * ((99 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH4)) = N3.frac (35224794501669349092569055173910219581996024719) (((693 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (35224794501669349092569055173910219581996024719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) = (35224794501669349092569055173910219581996024719 : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH4)) = q11EdgeS005G019082P03AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P03AtanDown ^ 2) 3 2 q11EdgeS005G019082P03AtanH4 q11EdgeS005G019082P03AtanH3 q11EdgeS005G019082P03AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f4455cf9409470c5 : q11EdgeS005G019082P03AtanH2 = N3.frac (4658715934346681687708211277573837383563704157825956730082162345852877) (((3465 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanH2_exact : hsum (-q11EdgeS005G019082P03AtanDown ^ 2) 2 4 = q11EdgeS005G019082P03AtanH2 := by
  have hBridge1 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge8 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (-68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P03AtanH2 = N3.frac (4658715934346681687708211277573837383563704157825956730082162345852877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f4455cf9409470c5
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P03AtanH3 = N3.frac (35224794501669349092569055173910219581996024719) (((693 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_9efdb0bba9606549
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-68672228799480815161 : Int) * (35224794501669349092569055173910219581996024719 : Int) * (((693 * 2 ^ 222 : Nat) : Int) : Int) = (-2418965147433331343569817250462726128786222675839490453807625964759 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((693 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH3) = N3.frac (-2418965147433331343569817250462726128786222675839490453807625964759) (((693 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 222 : Nat) : Int) + (-2418965147433331343569817250462726128786222675839490453807625964759 : Int) * 5) * (((3465 * 2 ^ 222 : Nat) : Int) : Int) = (4658715934346681687708211277573837383563704157825956730082162345852877 : Int) * 5 * ((693 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH3)) = N3.frac (4658715934346681687708211277573837383563704157825956730082162345852877) (((3465 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (4658715934346681687708211277573837383563704157825956730082162345852877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) = (4658715934346681687708211277573837383563704157825956730082162345852877 : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH3)) = q11EdgeS005G019082P03AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P03AtanDown ^ 2) 2 3 q11EdgeS005G019082P03AtanH3 q11EdgeS005G019082P03AtanH2 q11EdgeS005G019082P03AtanH3_exact hBridge33
private theorem root158SharedFracBridge_a067d4a0a96c46a6 : q11EdgeS005G019082P03AtanH1 = N3.frac (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883) (((3465 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanH1_exact : hsum (-q11EdgeS005G019082P03AtanDown ^ 2) 1 5 = q11EdgeS005G019082P03AtanH1 := by
  have hBridge1 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge8 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (-68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P03AtanH1 = N3.frac (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a067d4a0a96c46a6
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P03AtanH2 = N3.frac (4658715934346681687708211277573837383563704157825956730082162345852877) (((3465 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_f4455cf9409470c5
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68672228799480815161 : Int) * (4658715934346681687708211277573837383563704157825956730082162345852877 : Int) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (-319924406555242368696747915990073833746954894229137708157677595478224826567954111737068197 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH2) = N3.frac (-319924406555242368696747915990073833746954894229137708157677595478224826567954111737068197) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) + (-319924406555242368696747915990073833746954894229137708157677595478224826567954111737068197 : Int) * 3) * (((3465 * 2 ^ 296 : Nat) : Int) : Int) = (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883 : Int) * 3 * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH2)) = N3.frac (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883) (((3465 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) = (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883 : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH2)) = q11EdgeS005G019082P03AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P03AtanDown ^ 2) 1 4 q11EdgeS005G019082P03AtanH2 q11EdgeS005G019082P03AtanH1 q11EdgeS005G019082P03AtanH2_exact hBridge33
private theorem root158SharedFracBridge_7908adaa911b3591 : q11EdgeS005G019082P03AtanH0 = N3.frac (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997) (((3465 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanH0_exact : hsum (-q11EdgeS005G019082P03AtanDown ^ 2) 0 6 = q11EdgeS005G019082P03AtanH0 := by
  have hBridge1 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge6 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge8 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (-68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G019082P03AtanH0 = N3.frac (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7908adaa911b3591
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G019082P03AtanH1 = N3.frac (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883) (((3465 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_a067d4a0a96c46a6
  have hInt20 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-68672228799480815161 : Int) * (146728610135090471983806675216061912167155919773530635384638711092291175250097914365876929883 : Int) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (-10076180686626752530942281180457346388029258773879802989647768154073176150704002489772964571162649629464880356163 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((3465 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH1) = N3.frac (-10076180686626752530942281180457346388029258773879802989647768154073176150704002489772964571162649629464880356163) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) + (-10076180686626752530942281180457346388029258773879802989647768154073176150704002489772964571162649629464880356163 : Int) * 1) * (((3465 * 2 ^ 370 : Nat) : Int) : Int) = (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997 : Int) * 1 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH1)) = N3.frac (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997) (((3465 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) = (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997 : Int) * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G019082P03AtanDown ^ 2)) * q11EdgeS005G019082P03AtanH1)) = q11EdgeS005G019082P03AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G019082P03AtanDown ^ 2) 0 5 q11EdgeS005G019082P03AtanH1 q11EdgeS005G019082P03AtanH0 q11EdgeS005G019082P03AtanH1_exact hBridge33
theorem q11EdgeS005G019082P03AtanP0_exact : (q11EdgeS005G019082P03AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G019082P03AtanP0 := by
  have hBridge1 : q11EdgeS005G019082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G019082P03AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_c2ce344d5308c949 : q11EdgeS005G019082P03AtanP1 = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanP1_exact : (q11EdgeS005G019082P03AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G019082P03AtanP1 := by
  have hBridge1 : q11EdgeS005G019082P03AtanP1 = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c2ce344d5308c949
  have hBridge2 : q11EdgeS005G019082P03AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G019082P03AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge10 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (68672228799480815161 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 1 * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P03AtanP0 * (q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (68672228799480815161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) = (68672228799480815161 : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P03AtanP0 * (q11EdgeS005G019082P03AtanDown ^ 2)) = q11EdgeS005G019082P03AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03AtanDown ^ 2) 0 q11EdgeS005G019082P03AtanP0 q11EdgeS005G019082P03AtanP1 q11EdgeS005G019082P03AtanP0_exact hBridge19
private theorem root158SharedFracBridge_10ab0722e5d75382 : q11EdgeS005G019082P03AtanP2 = N3.frac (4715875008288242279893671226497047455921) (((1 * 2 ^ 148 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanP2_exact : (q11EdgeS005G019082P03AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G019082P03AtanP2 := by
  have hBridge1 : q11EdgeS005G019082P03AtanP2 = N3.frac (4715875008288242279893671226497047455921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_10ab0722e5d75382
  have hBridge2 : q11EdgeS005G019082P03AtanP1 = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := root158SharedFracBridge_c2ce344d5308c949
  have hBridge3 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge10 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (68672228799480815161 : Int) * (68672228799480815161 : Int) * (((1 * 2 ^ 148 : Nat) : Int) : Int) = (4715875008288242279893671226497047455921 : Int) * ((1 * 2 ^ 74 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P03AtanP1 * (q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (4715875008288242279893671226497047455921) (((1 * 2 ^ 148 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (4715875008288242279893671226497047455921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) = (4715875008288242279893671226497047455921 : Int) * ((1 * 2 ^ 148 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P03AtanP1 * (q11EdgeS005G019082P03AtanDown ^ 2)) = q11EdgeS005G019082P03AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03AtanDown ^ 2) 1 q11EdgeS005G019082P03AtanP1 q11EdgeS005G019082P03AtanP2 q11EdgeS005G019082P03AtanP1_exact hBridge19
private theorem root158SharedFracBridge_a36ee1734dee7f60 : q11EdgeS005G019082P03AtanP3 = N3.frac (323849647558923659387769575404302276784617024607422296018281) (((1 * 2 ^ 222 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanP3_exact : (q11EdgeS005G019082P03AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G019082P03AtanP3 := by
  have hBridge1 : q11EdgeS005G019082P03AtanP3 = N3.frac (323849647558923659387769575404302276784617024607422296018281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a36ee1734dee7f60
  have hBridge2 : q11EdgeS005G019082P03AtanP2 = N3.frac (4715875008288242279893671226497047455921) (((1 * 2 ^ 148 : Nat) : Int)) := root158SharedFracBridge_10ab0722e5d75382
  have hBridge3 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge10 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 148 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 148 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (4715875008288242279893671226497047455921 : Int) * (68672228799480815161 : Int) * (((1 * 2 ^ 222 : Nat) : Int) : Int) = (323849647558923659387769575404302276784617024607422296018281 : Int) * ((1 * 2 ^ 148 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P03AtanP2 * (q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (323849647558923659387769575404302276784617024607422296018281) (((1 * 2 ^ 222 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (323849647558923659387769575404302276784617024607422296018281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) = (323849647558923659387769575404302276784617024607422296018281 : Int) * ((1 * 2 ^ 222 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P03AtanP2 * (q11EdgeS005G019082P03AtanDown ^ 2)) = q11EdgeS005G019082P03AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03AtanDown ^ 2) 2 q11EdgeS005G019082P03AtanP2 q11EdgeS005G019082P03AtanP3 q11EdgeS005G019082P03AtanP2_exact hBridge19
private theorem root158SharedFracBridge_0932c746b02c1c68 : q11EdgeS005G019082P03AtanP4 = N3.frac (22239477093797629192082093680730568470138767596736379262791258231729538437958241) (((1 * 2 ^ 296 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanP4_exact : (q11EdgeS005G019082P03AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G019082P03AtanP4 := by
  have hBridge1 : q11EdgeS005G019082P03AtanP4 = N3.frac (22239477093797629192082093680730568470138767596736379262791258231729538437958241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0932c746b02c1c68
  have hBridge2 : q11EdgeS005G019082P03AtanP3 = N3.frac (323849647558923659387769575404302276784617024607422296018281) (((1 * 2 ^ 222 : Nat) : Int)) := root158SharedFracBridge_a36ee1734dee7f60
  have hBridge3 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge10 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 222 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 222 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (323849647558923659387769575404302276784617024607422296018281 : Int) * (68672228799480815161 : Int) * (((1 * 2 ^ 296 : Nat) : Int) : Int) = (22239477093797629192082093680730568470138767596736379262791258231729538437958241 : Int) * ((1 * 2 ^ 222 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P03AtanP3 * (q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (22239477093797629192082093680730568470138767596736379262791258231729538437958241) (((1 * 2 ^ 296 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (22239477093797629192082093680730568470138767596736379262791258231729538437958241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) = (22239477093797629192082093680730568470138767596736379262791258231729538437958241 : Int) * ((1 * 2 ^ 296 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P03AtanP3 * (q11EdgeS005G019082P03AtanDown ^ 2)) = q11EdgeS005G019082P03AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03AtanDown ^ 2) 3 q11EdgeS005G019082P03AtanP3 q11EdgeS005G019082P03AtanP4 q11EdgeS005G019082P03AtanP3_exact hBridge19
private theorem root158SharedFracBridge_bc186c38e1861ff0 : q11EdgeS005G019082P03AtanP5 = N3.frac (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801) (((1 * 2 ^ 370 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanP5_exact : (q11EdgeS005G019082P03AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G019082P03AtanP5 := by
  have hBridge1 : q11EdgeS005G019082P03AtanP5 = N3.frac (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc186c38e1861ff0
  have hBridge2 : q11EdgeS005G019082P03AtanP4 = N3.frac (22239477093797629192082093680730568470138767596736379262791258231729538437958241) (((1 * 2 ^ 296 : Nat) : Int)) := root158SharedFracBridge_0932c746b02c1c68
  have hBridge3 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge10 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 296 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 296 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (22239477093797629192082093680730568470138767596736379262791258231729538437958241 : Int) * (68672228799480815161 : Int) * (((1 * 2 ^ 370 : Nat) : Int) : Int) = (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801 : Int) * ((1 * 2 ^ 296 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P03AtanP4 * (q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801) (((1 * 2 ^ 370 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) = (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801 : Int) * ((1 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P03AtanP4 * (q11EdgeS005G019082P03AtanDown ^ 2)) = q11EdgeS005G019082P03AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03AtanDown ^ 2) 4 q11EdgeS005G019082P03AtanP4 q11EdgeS005G019082P03AtanP5 q11EdgeS005G019082P03AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b4e105fe476810dd : q11EdgeS005G019082P03AtanP6 = N3.frac (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961) (((1 * 2 ^ 444 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanP6_exact : (q11EdgeS005G019082P03AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G019082P03AtanP6 := by
  have hBridge1 : q11EdgeS005G019082P03AtanP6 = N3.frac (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b4e105fe476810dd
  have hBridge2 : q11EdgeS005G019082P03AtanP5 = N3.frac (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801) (((1 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_bc186c38e1861ff0
  have hBridge3 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-8286870869 : Int) * (-8286870869 : Int) * (((1 * 2 ^ 74 : Nat) : Int) : Int) = (68672228799480815161 : Int) * 137438953472 * 137438953472 := rfl
  have hBridge8 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G019082P03AtanDown ^ 2) = (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanDown) := pow_two q11EdgeS005G019082P03AtanDown
  have hBridge10 : (q11EdgeS005G019082P03AtanDown ^ 2) = N3.frac (68672228799480815161) (((1 * 2 ^ 74 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 74 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 74 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1527234459366083453441833175615490907253022398559559297655606617936219065234215005692085139157691801 : Int) * (68672228799480815161 : Int) * (((1 * 2 ^ 444 : Nat) : Int) : Int) = (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961 : Int) * ((1 * 2 ^ 370 : Nat) : Int) * ((1 * 2 ^ 74 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G019082P03AtanP5 * (q11EdgeS005G019082P03AtanDown ^ 2)) = N3.frac (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961) (((1 * 2 ^ 444 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) = (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961 : Int) * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G019082P03AtanP5 * (q11EdgeS005G019082P03AtanDown ^ 2)) = q11EdgeS005G019082P03AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G019082P03AtanDown ^ 2) 5 q11EdgeS005G019082P03AtanP5 q11EdgeS005G019082P03AtanP6 q11EdgeS005G019082P03AtanP5_exact hBridge19
def q11EdgeS005G019082P03AtanSeries : QI := ⟨((-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141 : Rat) / (45045 * 2 ^ 481)), ((-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931 : Rat) / (45045 * 2 ^ 481))⟩
def q11EdgeS005G019082P03AtanShifted : QI := ⟨((4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G019082P03AtanPositive : QI := ⟨((4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Rat) / (4295825958251953125 * 2 ^ 481)), ((4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Rat) / (4295825958251953125 * 2 ^ 481))⟩
def q11EdgeS005G019082P03AtanValue : QI := ⟨((-101571042441 : Rat) / 549755813888), ((-12696380305 : Rat) / 68719476736)⟩
private theorem root158SharedFracBridge_bef4294d36d5ccb1 : q11EdgeS005G019082P03AtanSeries.lo = N3.frac (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_2122013545e11d56 : q11EdgeS005G019082P03AtanSeries.hi = N3.frac (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931) (((45045 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanSeries_exact : atser q11EdgeS005G019082P03AtanRatio = q11EdgeS005G019082P03AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G019082P03AtanRatio q11EdgeS005G019082P03AtanDown q11EdgeS005G019082P03AtanUp q11EdgeS005G019082P03AtanH0 q11EdgeS005G019082P03AtanP6 q11EdgeS005G019082P03AtanSeries
    q11EdgeS005G019082P03AtanDown_exact q11EdgeS005G019082P03AtanUp_exact q11EdgeS005G019082P03AtanH0_exact q11EdgeS005G019082P03AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P03AtanDown = N3.frac (-8286870869) (137438953472) := by simp only [q11EdgeS005G019082P03AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082P03AtanUp = N3.frac (-66294966951) (1099511627776) := by simp only [q11EdgeS005G019082P03AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G019082P03AtanH0 = N3.frac (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997) (((3465 * 2 ^ 370 : Nat) : Int)) := root158SharedFracBridge_7908adaa911b3591
  have hBridge7 : q11EdgeS005G019082P03AtanP6 = N3.frac (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961) (((1 * 2 ^ 444 : Nat) : Int)) := root158SharedFracBridge_b4e105fe476810dd
  have hInt8 : 0 < (137438953472 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-8286870869 : Int) * 1 < (0 : Int) * 137438953472 := by decide +kernel
  have hBridge11 : q11EdgeS005G019082P03AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 370 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 370 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-8286870869 : Int) * (8322928669808177353337397193123596720665272533960664429459133765397649598399945092270385273537738271720325524087997 : Int) * (((3465 * 2 ^ 407 : Nat) : Int) : Int) = (-68971035138598304727357196727978300780984977261624443252369401026448062658050053996334972794686479856065572100761980131859393 : Int) * 137438953472 * ((3465 * 2 ^ 370 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanH0) = N3.frac (-68971035138598304727357196727978300780984977261624443252369401026448062658050053996334972794686479856065572100761980131859393) (((3465 * 2 ^ 407 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G019082P03AtanDown) = N3.frac (8286870869) (137438953472) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-8286870869) (137438953472))
  have hInt18 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 444 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 444 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (8286870869 : Int) * (104878594224039068897750483247461810254052346272818722149513582643845940255305588051627816610295221331608189986686194961 : Int) * (((1 * 2 ^ 481 : Nat) : Int) : Int) = (869115367256861019566652419254063793584311877529322195098609170531110924425606300317949021497929795142811298522487326866765491109 : Int) * 137438953472 * ((1 * 2 ^ 444 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G019082P03AtanDown) * q11EdgeS005G019082P03AtanP6) = N3.frac (869115367256861019566652419254063793584311877529322195098609170531110924425606300317949021497929795142811298522487326866765491109) (((1 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (869115367256861019566652419254063793584311877529322195098609170531110924425606300317949021497929795142811298522487326866765491109 : Int) * 1 * (((13 * 2 ^ 481 : Nat) : Int) : Int) = (869115367256861019566652419254063793584311877529322195098609170531110924425606300317949021497929795142811298522487326866765491109 : Int) * ((1 * 2 ^ 481 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G019082P03AtanDown) * q11EdgeS005G019082P03AtanP6) / (13 : Rat)) = N3.frac (869115367256861019566652419254063793584311877529322195098609170531110924425606300317949021497929795142811298522487326866765491109) (((13 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-68971035138598304727357196727978300780984977261624443252369401026448062658050053996334972794686479856065572100761980131859393 : Int) * ((13 * 2 ^ 481 : Nat) : Int) - (869115367256861019566652419254063793584311877529322195098609170531110924425606300317949021497929795142811298522487326866765491109 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanH0) - (((-q11EdgeS005G019082P03AtanDown) * q11EdgeS005G019082P03AtanP6) / (13 : Rat))) = N3.frac (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 407 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 407 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-68971035138598304727357196727978300780984977261624443252369401026448062658050053996334972794686479856065572100761980131859393 : Int) * ((13 * 2 ^ 481 : Nat) : Int) + (869115367256861019566652419254063793584311877529322195098609170531110924425606300317949021497929795142811298522487326866765491109 : Int) * ((3465 * 2 ^ 407 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-16936738240621738832033842397011522332607099493057974346768818010683558043777018292472400159594620450466297543581487791270766675787368898989685326771 : Int) * ((3465 * 2 ^ 407 : Nat) : Int) * ((13 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanH0) + (((-q11EdgeS005G019082P03AtanDown) * q11EdgeS005G019082P03AtanP6) / (13 : Rat))) = N3.frac (-16936738240621738832033842397011522332607099493057974346768818010683558043777018292472400159594620450466297543581487791270766675787368898989685326771) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (137438953472 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-66294966951 : Int) * 137438953472 - (-8286870869 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 137438953472 := by decide +kernel
  have hBridge44 : (q11EdgeS005G019082P03AtanUp - q11EdgeS005G019082P03AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-16936738240621738832033842397011522332607099493057974346768818010683558043777018292472400159594620450466297543581487791270766675787368898989685326771 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 481 : Nat) : Int)) * (((45045 * 2 ^ 481 : Nat) : Int) : Int) = (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanH0) + (((-q11EdgeS005G019082P03AtanDown) * q11EdgeS005G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P03AtanUp - q11EdgeS005G019082P03AtanDown)) = N3.frac (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931) (((45045 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G019082P03AtanSeries.lo = N3.frac (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bef4294d36d5ccb1
  have hBridge53 : q11EdgeS005G019082P03AtanSeries.hi = N3.frac (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2122013545e11d56
  have hInt54 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanH0) - (((-q11EdgeS005G019082P03AtanDown) * q11EdgeS005G019082P03AtanP6) / (13 : Rat))) = q11EdgeS005G019082P03AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) = (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G019082P03AtanDown * q11EdgeS005G019082P03AtanH0) + (((-q11EdgeS005G019082P03AtanDown) * q11EdgeS005G019082P03AtanP6) / (13 : Rat))) + (q11EdgeS005G019082P03AtanUp - q11EdgeS005G019082P03AtanDown)) = q11EdgeS005G019082P03AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_15ac60a0ce26bc7a : q11EdgeS005G019082P03AtanShifted.lo = N3.frac (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_b07d043bdc1aeee9 : q11EdgeS005G019082P03AtanShifted.hi = N3.frac (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanShifted_exact : atanS q11EdgeS005G019082P03AtanReduced = q11EdgeS005G019082P03AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G019082P03AtanReduced q11EdgeS005G019082P03AtanRatio q11EdgeS005G019082P03AtanIndex q11EdgeS005G019082P03AtanSeries q11EdgeS005G019082P03AtanShifted
    q11EdgeS005G019082P03AtanIndex_exact q11EdgeS005G019082P03AtanRatio_exact q11EdgeS005G019082P03AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G019082P03AtanSeries.lo = N3.frac (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_bef4294d36d5ccb1
  have hBridge9 : q11EdgeS005G019082P03AtanSeries.hi = N3.frac (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931) (((45045 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_2122013545e11d56
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-16936738240621744855003337487058387929508364923720063886050129288886370077138570073071106429046281653853016524234968130953065436624544085674538712141 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G019082P03AtanSeries.lo) = N3.frac (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 481 : Nat) : Int) + (-16936738240365954063784657925255316934745262272355163603861316119860278934229425349245306335717837045158473482560514761694561519654430882346240426931 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) = (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G019082P03AtanSeries.hi) = N3.frac (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G019082P03AtanShifted.lo = N3.frac (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15ac60a0ce26bc7a
  have hBridge21 : q11EdgeS005G019082P03AtanShifted.hi = N3.frac (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b07d043bdc1aeee9
  have hInt22 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G019082P03AtanSeries.lo) = q11EdgeS005G019082P03AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G019082P03AtanSeries.hi) = q11EdgeS005G019082P03AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G019082P03AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_832b1d3f005964c2 : q11EdgeS005G019082P03AtanPositive.lo = N3.frac (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_344740a6837a6bb8 : q11EdgeS005G019082P03AtanPositive.hi = N3.frac (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := by simp only [q11EdgeS005G019082P03AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G019082P03AtanPositive_exact : atanP q11EdgeS005G019082P03AtanMagnitude = q11EdgeS005G019082P03AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G019082P03AtanMagnitude q11EdgeS005G019082P03AtanReduced q11EdgeS005G019082P03AtanShifted q11EdgeS005G019082P03AtanPositive
    q11EdgeS005G019082P03AtanReduced_exact q11EdgeS005G019082P03AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P03AtanMagnitude = N3.frac (5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (27087600270312500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (5062346892143699083 : Int) * 1 ≤ (1 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P03AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P03AtanShifted.lo = N3.frac (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_15ac60a0ce26bc7a
  have hBridge10 : q11EdgeS005G019082P03AtanShifted.hi = N3.frac (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_b07d043bdc1aeee9
  have hBridge11 : q11EdgeS005G019082P03AtanPositive.lo = N3.frac (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_832b1d3f005964c2
  have hBridge12 : q11EdgeS005G019082P03AtanPositive.hi = N3.frac (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_344740a6837a6bb8
  have hInt13 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G019082P03AtanShifted.lo = q11EdgeS005G019082P03AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 481 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) = (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G019082P03AtanShifted.hi = q11EdgeS005G019082P03AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G019082P03AtanValue_exact : atanI q11EdgeS005G019082P03AtanArgument = q11EdgeS005G019082P03AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G019082P03AtanArgument q11EdgeS005G019082P03AtanMagnitude q11EdgeS005G019082P03AtanPositive q11EdgeS005G019082P03AtanValue
    q11EdgeS005G019082P03AtanMagnitude_exact q11EdgeS005G019082P03AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P03AtanArgument = N3.frac (-5062346892143699083) (27087600270312500000) := by simp only [q11EdgeS005G019082P03AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (27087600270312500000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (-5062346892143699083 : Int) * 1 < (0 : Int) * 27087600270312500000 := by decide +kernel
  have hBridge8 : q11EdgeS005G019082P03AtanArgument < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G019082P03AtanPositive.lo = N3.frac (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_832b1d3f005964c2
  have hBridge10 : q11EdgeS005G019082P03AtanPositive.hi = N3.frac (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := root158SharedFracBridge_344740a6837a6bb8
  have hBridge11 : (-q11EdgeS005G019082P03AtanPositive.hi) = N3.frac (-4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge10).trans (N3.neg (4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt12 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : (-203142084882 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) ≤ (-4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 6747345004091774671329362705569827455471428322932452321336204820395303503480203727874723328718707724658317390231085311550231711742613964303169849958584059045085184 rfl
  have hInt14 : (-4955353842080515174143988137196324693106228823644400006058316490165239337051945524300546459254350723834792053739745158459047096725968899425098317827840508607588541 : Int) * 1099511627776 < ((-203142084882 : Int)+1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 20073631911073910994294120421267555098095619432565217945854866736902378300249109618667480271686984536254464155858804468174929662249073965159614150041415940954914815 rfl
  have hBridge15 : (rdn (-q11EdgeS005G019082P03AtanPositive.hi)) = N3.frac (-203142084882) 1099511627776 := root129_rdn_cert (-203142084882 : Int) hInt12 hBridge11 hInt13 hInt14
  have hBridge16 : (-q11EdgeS005G019082P03AtanPositive.lo) = N3.frac (-4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge9).trans (N3.neg (4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723) (((4295825958251953125 * 2 ^ 481 : Nat) : Int)))
  have hInt17 : 0 < ((4295825958251953125 * 2 ^ 481) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 481 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((-203142084880 : Int)-1) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) < (-4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 6747976617197854998500260933101609435104229921715934192219329266717499363143244991148659258848692433956838560046372130520789926512372834520244861993457469150461951 rfl
  have hInt19 : (-4955353842056121063294497378720162118813717947920653421437020982508048475839124744041309210525694910796173985490573581709046950487683048076068767135483048276006723 : Int) * 1099511627776 ≤ (-203142084880 : Int) * ((4295825958251953125 * 2 ^ 481 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 20073000297967830667123222193735773118462817833781736074971742290580182440586068355393544341556999826955942986043517649204371447479315094942539138006542530849538048 rfl
  have hBridge20 : (rup (-q11EdgeS005G019082P03AtanPositive.lo)) = N3.frac (-203142084880) 1099511627776 := root129_rup_cert (-203142084880 : Int) hInt17 hBridge16 hInt18 hInt19
  have hBridge21 : q11EdgeS005G019082P03AtanValue.lo = N3.frac (-101571042441) (549755813888) := by simp only [q11EdgeS005G019082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge22 : q11EdgeS005G019082P03AtanValue.hi = N3.frac (-12696380305) (68719476736) := by simp only [q11EdgeS005G019082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (-203142084882 : Int) * 549755813888 = (-101571042441 : Int) * 1099511627776 := by decide +kernel
  have hBridge26 : (rdn (-q11EdgeS005G019082P03AtanPositive.hi)) = q11EdgeS005G019082P03AtanValue.lo := by simpa only [hBridge15, hBridge21] using N3.eq hInt23 hInt24 hInt25
  have hInt27 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (-203142084880 : Int) * 68719476736 = (-12696380305 : Int) * 1099511627776 := by decide +kernel
  have hBridge30 : (rup (-q11EdgeS005G019082P03AtanPositive.lo)) = q11EdgeS005G019082P03AtanValue.hi := by simpa only [hBridge20, hBridge22] using N3.eq hInt27 hInt28 hInt29
  simp only [q11QIFields082, if_pos hBridge8, rnd, neg]
  exact ⟨hBridge26, hBridge30⟩
def q11EdgeS005G019082P03 : EV := ⟨⟨((5451710831 : Rat) / 1099511627776), ((2725855417 : Rat) / 549755813888)⟩, ⟨((-8808089955 : Rat) / 549755813888), ((-17616179909 : Rat) / 1099511627776)⟩, ⟨((-101571042441 : Rat) / 549755813888), ((-12696380305 : Rat) / 68719476736)⟩⟩
theorem q11EdgeS005G019082P03AtU_exact : edge q11EdgeS005G019082P03U q11EdgeS005G019082Y = q11EdgeS005G019082P03 := by
  refine q11Edge082_exact q11EdgeS005G019082P03U q11EdgeS005G019082Y q11EdgeS005G019082P03LogArgument q11EdgeS005G019082P03AtanArgument q11EdgeS005G019082P03LogValue q11EdgeS005G019082P03AtanValue q11EdgeS005G019082P03
    q11EdgeS005G019082P03LogArgument_exact q11EdgeS005G019082P03AtanArgument_exact q11EdgeS005G019082P03LogValue_exact q11EdgeS005G019082P03AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G019082P03U = N3.frac (-15187040676431097249) (84004946370525151250) := by simp only [q11EdgeS005G019082P03U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G019082Y = N3.frac (65010240648750000) (67203957096420121) := by simp only [q11EdgeS005G019082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt16 : 0 < (84004946370525151250 : Int) := by decide +kernel
  have hInt17 : 0 < (1 : Int) := by decide +kernel
  have hInt18 : (-15187040676431097249 : Int) * 1 < (0 : Int) * 84004946370525151250 := by decide +kernel
  have hBridge19 : q11EdgeS005G019082P03U < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (67203957096420121 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 67203957096420121 ≤ (65010240648750000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G019082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G019082P03LogValue.lo = N3.frac (-8808089955) (274877906944) := by simp only [q11EdgeS005G019082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G019082P03LogValue.hi = N3.frac (-17616179909) (549755813888) := by simp only [q11EdgeS005G019082P03LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (-8808089955 : Int) * (549755813888 : Int) = (-8808089955 : Int) * 2 * 274877906944 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.lo) = N3.frac (-8808089955) (549755813888) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (-17616179909 : Int) * (1099511627776 : Int) = (-17616179909 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.hi) = N3.frac (-17616179909) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G019082P03AtanValue.lo = N3.frac (-101571042441) (549755813888) := by simp only [q11EdgeS005G019082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G019082P03AtanValue.hi = N3.frac (-12696380305) (68719476736) := by simp only [q11EdgeS005G019082P03AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((-17616179909 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-1117127807685 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.hi) - (1 : Rat)) = N3.frac (-1117127807685) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (18472883065018338455767220224000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (-15187040676431097249 : Int) * (-1117127807685 : Int) * (18472883065018338455767220224000 : Int) = (3393173091216878223946880911713 : Int) * 84004946370525151250 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.hi) - (1 : Rat))) = N3.frac (3393173091216878223946880911713) (18472883065018338455767220224000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (65010240648750000 : Int) * (-101571042441 : Int) * (2309110383127292306970902528 : Int) = (-412697369502113101474921875 : Int) * 67203957096420121 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.lo) = N3.frac (-412697369502113101474921875) (2309110383127292306970902528) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (18472883065018338455767220224000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2309110383127292306970902528 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (18472883065018338455767220224000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((3393173091216878223946880911713 : Int) * 2309110383127292306970902528 + (-412697369502113101474921875 : Int) * 18472883065018338455767220224000) * (18472883065018338455767220224000 : Int) = (91594135199973412147505911713 : Int) * 18472883065018338455767220224000 * 2309110383127292306970902528 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.lo)) = N3.frac (91594135199973412147505911713) (18472883065018338455767220224000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((-8808089955 : Int) * 1 - (1 : Int) * 549755813888) * (549755813888 : Int) = (-558563903843 : Int) * 549755813888 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.lo) - (1 : Rat)) = N3.frac (-558563903843) (549755813888) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (84004946370525151250 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (-15187040676431097249 : Int) * (-558563903843 : Int) * (46182207662545846139418050560000 : Int) = (8482932728049789080205417827907 : Int) * 84004946370525151250 * 549755813888 := by decide +kernel
  have hBridge67 : (q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.lo) - (1 : Rat))) = N3.frac (8482932728049789080205417827907) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (67203957096420121 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (288638797890911538371362816 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (65010240648750000 : Int) * (-12696380305 : Int) * (288638797890911538371362816 : Int) = (-51587171187256245179296875 : Int) * 67203957096420121 * 68719476736 := by decide +kernel
  have hBridge72 : (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.hi) = N3.frac (-51587171187256245179296875) (288638797890911538371362816) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (288638797890911538371362816 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (46182207662545846139418050560000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((8482932728049789080205417827907 : Int) * 288638797890911538371362816 + (-51587171187256245179296875 : Int) * 46182207662545846139418050560000) * (46182207662545846139418050560000 : Int) = (228985338088789851517917827907 : Int) * 46182207662545846139418050560000 * 288638797890911538371362816 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.hi)) = N3.frac (228985338088789851517917827907) (46182207662545846139418050560000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (18472883065018338455767220224000 : Nat) := by decide +kernel
  have hInt79 : (5451710831 : Int) * 18472883065018338455767220224000 ≤ (91594135199973412147505911713 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (91594135199973412147505911713 : Int) * 1099511627776 < ((5451710831 : Int)+1) * 18472883065018338455767220224000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.lo))) = N3.frac (5451710831) 1099511627776 := root129_rdn_cert (5451710831 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (46182207662545846139418050560000 : Nat) := by decide +kernel
  have hInt83 : ((5451710834 : Int)-1) * 46182207662545846139418050560000 < (228985338088789851517917827907 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (228985338088789851517917827907 : Int) * 1099511627776 ≤ (5451710834 : Int) * 46182207662545846139418050560000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.hi))) = N3.frac (5451710834) 1099511627776 := root129_rup_cert (5451710834 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G019082P03.g.lo = N3.frac (5451710831) (1099511627776) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (5451710831 : Int) * 1099511627776 = (5451710831 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.hi) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.lo))) = q11EdgeS005G019082P03.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G019082P03.g.hi = N3.frac (2725855417) (549755813888) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (5451710834 : Int) * 549755813888 = (2725855417 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G019082P03U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.lo) - (1 : Rat))) + (q11EdgeS005G019082Y * q11EdgeS005G019082P03AtanValue.hi))) = q11EdgeS005G019082P03.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G019082P03.l.lo = N3.frac (-8808089955) (549755813888) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (-8808089955 : Int) * 549755813888 = (-8808089955 : Int) * 549755813888 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.lo) = q11EdgeS005G019082P03.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G019082P03.l.hi = N3.frac (-17616179909) (1099511627776) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (-17616179909 : Int) * 1099511627776 = (-17616179909 : Int) * 1099511627776 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G019082P03LogValue.hi) = q11EdgeS005G019082P03.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G019082P03.a.lo = N3.frac (-101571042441) (549755813888) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (-101571042441 : Int) * 549755813888 = (-101571042441 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G019082P03AtanValue.lo = q11EdgeS005G019082P03.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G019082P03.a.hi = N3.frac (-12696380305) (68719476736) := by simp only [q11EdgeS005G019082P03, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (68719476736 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (-12696380305 : Int) * 68719476736 = (-12696380305 : Int) * 68719476736 := by decide +kernel
  have hBridge115 : q11EdgeS005G019082P03AtanValue.hi = q11EdgeS005G019082P03.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_neg (not_le_of_gt hBridge19), if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G019082P03_exact : edge (q11EdgeS005G019082X - pinnedEdge 3) q11EdgeS005G019082Y = q11EdgeS005G019082P03 := by
  rw [q11EdgeS005G019082P03U_exact]
  exact q11EdgeS005G019082P03AtU_exact

end Li2Lean.P0.Q11Data
end
