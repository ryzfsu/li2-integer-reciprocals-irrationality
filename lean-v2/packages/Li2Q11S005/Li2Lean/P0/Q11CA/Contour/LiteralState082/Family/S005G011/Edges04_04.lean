/-
Copyright (c) 2026 Ruiyi Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Author: Ruiyi Zhang (ryzfsu@gmail.com, https://github.com/ryzfsu)
-/
module
import N3IntBridge
public import Li2Lean.P0.Q11CA.Contour.LiteralState082.S005G011.Coordinates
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

def q11EdgeS005G011082P04U : Rat := ((120289567878012376099 : Rat) / 753885727751597005000)
def q11EdgeS005G011082P04LogArgument : Rat := ((737804234797200776204241700849011826457801 : Rat) / 568343690507555038615793327924970025000000)
def q11EdgeS005G011082P04AtanArgument : Rat := ((120289567878012376099 : Rat) / 850490831612500000000)
theorem q11EdgeS005G011082P04U_exact : q11EdgeS005G011082X - pinnedEdge 4 = q11EdgeS005G011082P04U := by
  have hBridge1 : q11EdgeS005G011082X = N3.frac (685703863691710129849) (753885727751597005000) := by simp only [q11EdgeS005G011082X, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : pinnedEdge 4 = N3.frac (24) (32) := by simp only [pinnedEdge, pinnedEdge32Units, List.getD, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (32 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((685703863691710129849 : Int) * 32 - (24 : Int) * 753885727751597005000) * (753885727751597005000 : Int) = (120289567878012376099 : Int) * 753885727751597005000 * 32 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082X - pinnedEdge 4) = N3.frac (120289567878012376099) (753885727751597005000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : q11EdgeS005G011082P04U = N3.frac (120289567878012376099) (753885727751597005000) := by simp only [q11EdgeS005G011082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (120289567878012376099 : Int) * 753885727751597005000 = (120289567878012376099 : Int) * 753885727751597005000 := by decide +kernel
  have hBridge12 : (q11EdgeS005G011082X - pinnedEdge 4) = q11EdgeS005G011082P04U := by simpa only [hBridge7, hBridge8] using N3.eq hInt9 hInt10 hInt11
  exact hBridge12
theorem q11EdgeS005G011082P04LogArgument_exact : q11EdgeS005G011082P04U ^ 2 + q11EdgeS005G011082Y ^ 2 = q11EdgeS005G011082P04LogArgument := by
  have hBridge1 : q11EdgeS005G011082P04U = N3.frac (120289567878012376099) (753885727751597005000) := by simp only [q11EdgeS005G011082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (120289567878012376099 : Int) * (120289567878012376099 : Int) * (568343690507555038615793327924970025000000 : Int) = (14469580140278946854085450849011826457801 : Int) * 753885727751597005000 * 753885727751597005000 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04U * q11EdgeS005G011082P04U) = N3.frac (14469580140278946854085450849011826457801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04U ^ 2) = (q11EdgeS005G011082P04U * q11EdgeS005G011082P04U) := pow_two q11EdgeS005G011082P04U
  have hBridge8 : (q11EdgeS005G011082P04U ^ 2) = N3.frac (14469580140278946854085450849011826457801) (568343690507555038615793327924970025000000) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (170098166322500000 : Int) * (170098166322500000 : Int) * (22733747620302201544631733116998801 : Int) = (28933386186276873174006250000000000 : Int) * 150777145550319401 * 150777145550319401 := by decide +kernel
  have hBridge14 : (q11EdgeS005G011082Y * q11EdgeS005G011082Y) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge9).trans (N3.mul hInt10 hInt11 hInt12 hInt13)
  have hBridge15 : (q11EdgeS005G011082Y ^ 2) = (q11EdgeS005G011082Y * q11EdgeS005G011082Y) := pow_two q11EdgeS005G011082Y
  have hBridge16 : (q11EdgeS005G011082Y ^ 2) = N3.frac (28933386186276873174006250000000000) (22733747620302201544631733116998801) := hBridge15.trans hBridge14
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (22733747620302201544631733116998801 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : ((14469580140278946854085450849011826457801 : Int) * 22733747620302201544631733116998801 + (28933386186276873174006250000000000 : Int) * 568343690507555038615793327924970025000000) * (568343690507555038615793327924970025000000 : Int) = (737804234797200776204241700849011826457801 : Int) * 568343690507555038615793327924970025000000 * 22733747620302201544631733116998801 := by decide +kernel
  have hBridge21 : ((q11EdgeS005G011082P04U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge8 hBridge16).trans (N3.add hInt17 hInt18 hInt19 hInt20)
  have hBridge22 : q11EdgeS005G011082P04LogArgument = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (737804234797200776204241700849011826457801 : Int) * 568343690507555038615793327924970025000000 = (737804234797200776204241700849011826457801 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge26 : ((q11EdgeS005G011082P04U ^ 2) + (q11EdgeS005G011082Y ^ 2)) = q11EdgeS005G011082P04LogArgument := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
theorem q11EdgeS005G011082P04AtanArgument_exact : q11EdgeS005G011082P04U / q11EdgeS005G011082Y = q11EdgeS005G011082P04AtanArgument := by
  have hBridge1 : q11EdgeS005G011082P04U = N3.frac (120289567878012376099) (753885727751597005000) := by simp only [q11EdgeS005G011082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt3 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (170098166322500000 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (120289567878012376099 : Int) * 150777145550319401 * (850490831612500000000 : Int) = (120289567878012376099 : Int) * 753885727751597005000 * (170098166322500000 : Int) := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P04U / q11EdgeS005G011082Y) = N3.frac (120289567878012376099) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge2).trans (N3.div hInt3 hInt6 hInt4 hInt5 hInt7)
  have hBridge9 : q11EdgeS005G011082P04AtanArgument = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (120289567878012376099 : Int) * 850490831612500000000 = (120289567878012376099 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P04U / q11EdgeS005G011082Y) = q11EdgeS005G011082P04AtanArgument := by simpa only [hBridge8, hBridge9] using N3.eq hInt10 hInt11 hInt12
  exact hBridge13
def q11EdgeS005G011082P04LogK : Int := 0
def q11EdgeS005G011082P04LogDown : Rat := ((356837046285 : Rat) / 274877906944)
def q11EdgeS005G011082P04LogUp : Rat := ((1427348185141 : Rat) / 1099511627776)
def q11EdgeS005G011082P04LogY : Rat := ((81959139341 : Rat) / 631714953229)
theorem q11EdgeS005G011082P04LogK_exact : logRed q11EdgeS005G011082P04LogArgument = q11EdgeS005G011082P04LogK := by
  have hBridge1 : q11EdgeS005G011082P04LogArgument = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (568343690507555038615793327924970025000000 : Nat) ≠ 0 := by decide +kernel
  have hInt3 : (255769309298566147032800152361642052382201 : Int) * 737804234797200776204241700849011826457801 + (-332030921928794877463492649021127075924466 : Int) * 568343690507555038615793327924970025000000 = 1 := by decide +kernel
  have hBridge4 : q11EdgeS005G011082P04LogArgument.num = (737804234797200776204241700849011826457801 : Int) ∧ q11EdgeS005G011082P04LogArgument.den = (568343690507555038615793327924970025000000 : Nat) := N3.canonical hInt2 (255769309298566147032800152361642052382201) (-332030921928794877463492649021127075924466) hInt3 hBridge1
  have hInt5 : (2 : Nat) ^ 139 ≤ 737804234797200776204241700849011826457801 := by decide +kernel
  have hInt6 : (737804234797200776204241700849011826457801 : Nat) < 2 ^ (139 + 1) := by decide +kernel
  have hBridge7 : Nat.log2 737804234797200776204241700849011826457801 = 139 := N3.log2 hInt5 hInt6
  have hInt8 : (2 : Nat) ^ 138 ≤ 568343690507555038615793327924970025000000 := by decide +kernel
  have hInt9 : (568343690507555038615793327924970025000000 : Nat) < 2 ^ (138 + 1) := by decide +kernel
  have hBridge10 : Nat.log2 568343690507555038615793327924970025000000 = 138 := N3.log2 hInt8 hInt9
  have hBridge11 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt12 : 0 ≤ (1 : Int) := by decide +kernel
  have hInt13 : ((2 : Int) ^ 1) = 2 := by decide +kernel
  have hBridge14 : pow2z (1 : Int) = (2 : Rat) := by rw [root129_pow2z_nonneg _ hInt12]; exact_mod_cast hInt13
  have hBridge15 : pow2z (1 : Int) = (2 : Rat) := hBridge14
  have hBridge16 : pow2z (1 : Int) = N3.frac (2) (1) := hBridge15.trans hBridge11
  have hInt17 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (1136687381015110077231586655849940050000000 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (737804234797200776204241700849011826457801 : Int) * 1 * (1136687381015110077231586655849940050000000 : Int) = (737804234797200776204241700849011826457801 : Int) * 568343690507555038615793327924970025000000 * (2 : Int) := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P04LogArgument / pow2z (1 : Int)) = N3.frac (737804234797200776204241700849011826457801) (1136687381015110077231586655849940050000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge1 hBridge16).trans (N3.div hInt17 hInt20 hInt18 hInt19 hInt21)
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
  have hInt39 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt40 : 0 < (3 : Int) := by decide +kernel
  have hInt41 : (737804234797200776204241700849011826457801 : Int) * 3 ≤ (4 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge42 : (q11EdgeS005G011082P04LogArgument / pow2z (1 : Int)) ≤ ((4 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge30] using N3.le hInt39 hInt40 hInt41
  have hInt43 : 0 < (1136687381015110077231586655849940050000000 : Int) := by decide +kernel
  have hInt44 : 0 < (3 : Int) := by decide +kernel
  have hInt45 : (737804234797200776204241700849011826457801 : Int) * 3 < (2 : Int) * 1136687381015110077231586655849940050000000 := by decide +kernel
  have hBridge46 : (q11EdgeS005G011082P04LogArgument / pow2z (1 : Int)) < ((2 : Rat) / (3 : Rat)) := by simpa only [hBridge22, hBridge38] using N3.lt hInt43 hInt44 hInt45
  have hInt47 : (139 : Int) - 138 = 1 := by decide +kernel
  have he : (Nat.log2 q11EdgeS005G011082P04LogArgument.num.natAbs : Int) - (Nat.log2 q11EdgeS005G011082P04LogArgument.den : Int) = 1 := by
    rw [hBridge4.1, hBridge4.2]
    change ((Nat.log2 737804234797200776204241700849011826457801 : Int) - (Nat.log2 568343690507555038615793327924970025000000 : Int)) = 1
    rw [hBridge7, hBridge10]
    exact hInt47
  exact root129_logRed_lower q11EdgeS005G011082P04LogArgument 1 he hBridge42 hBridge46
theorem q11EdgeS005G011082P04LogDown_exact : rdn (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK) = q11EdgeS005G011082P04LogDown := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogArgument = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (737804234797200776204241700849011826457801 : Int) * 1 * (568343690507555038615793327924970025000000 : Int) = (737804234797200776204241700849011826457801 : Int) * 568343690507555038615793327924970025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK) = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (568343690507555038615793327924970025000000 : Nat) := by decide +kernel
  have hInt17 : (1427348185140 : Int) * 568343690507555038615793327924970025000000 ≤ (737804234797200776204241700849011826457801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (737804234797200776204241700849011826457801 : Int) * 1099511627776 < ((1427348185140 : Int)+1) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge19 : (rdn (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK)) = N3.frac (1427348185140) 1099511627776 := root129_rdn_cert (1427348185140 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P04LogDown = N3.frac (356837046285) (274877906944) := by simp only [q11EdgeS005G011082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1427348185140 : Int) * 274877906944 = (356837046285 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK)) = q11EdgeS005G011082P04LogDown := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P04LogUp_exact : rup (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK) = q11EdgeS005G011082P04LogUp := by
  have hBridge1 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt2 : 0 ≤ (0 : Int) := by decide +kernel
  have hInt3 : ((2 : Int) ^ 0) = 1 := by decide +kernel
  have hBridge4 : pow2z (0 : Int) = (1 : Rat) := by rw [root129_pow2z_nonneg _ hInt2]; exact_mod_cast hInt3
  have hBridge5 : pow2z (0 : Int) = (1 : Rat) := hBridge4
  have hBridge6 : pow2z (0 : Int) = N3.frac (1) (1) := hBridge5.trans hBridge1
  have hBridge7 : pow2z q11EdgeS005G011082P04LogK = pow2z (0 : Int) := by simp only [q11EdgeS005G011082P04LogK]
  have hBridge8 : pow2z q11EdgeS005G011082P04LogK = N3.frac (1) (1) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogArgument = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt10 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (568343690507555038615793327924970025000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (737804234797200776204241700849011826457801 : Int) * 1 * (568343690507555038615793327924970025000000 : Int) = (737804234797200776204241700849011826457801 : Int) * 568343690507555038615793327924970025000000 * (1 : Int) := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK) = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge9 hBridge8).trans (N3.div hInt10 hInt13 hInt11 hInt12 hInt14)
  have hInt16 : 0 < (568343690507555038615793327924970025000000 : Nat) := by decide +kernel
  have hInt17 : ((1427348185141 : Int)-1) * 568343690507555038615793327924970025000000 < (737804234797200776204241700849011826457801 : Int) * 1099511627776 := by decide +kernel
  have hInt18 : (737804234797200776204241700849011826457801 : Int) * 1099511627776 ≤ (1427348185141 : Int) * 568343690507555038615793327924970025000000 := by decide +kernel
  have hBridge19 : (rup (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK)) = N3.frac (1427348185141) 1099511627776 := root129_rup_cert (1427348185141 : Int) hInt16 hBridge15 hInt17 hInt18
  have hBridge20 : q11EdgeS005G011082P04LogUp = N3.frac (1427348185141) (1099511627776) := by simp only [q11EdgeS005G011082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (1427348185141 : Int) * 1099511627776 = (1427348185141 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rup (q11EdgeS005G011082P04LogArgument / pow2z q11EdgeS005G011082P04LogK)) = q11EdgeS005G011082P04LogUp := by simpa only [hBridge19, hBridge20] using N3.eq hInt21 hInt22 hInt23
  exact hBridge24
theorem q11EdgeS005G011082P04LogY_exact : logCoordinate q11EdgeS005G011082P04LogDown = q11EdgeS005G011082P04LogY := by
  have hBridge1 : q11EdgeS005G011082P04LogDown = N3.frac (356837046285) (274877906944) := by simp only [q11EdgeS005G011082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt6 : ((356837046285 : Int) * 1 - (1 : Int) * 274877906944) * (274877906944 : Int) = (81959139341 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge7 : (q11EdgeS005G011082P04LogDown - (1 : Rat)) = N3.frac (81959139341) (274877906944) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge2).trans (N3.sub hInt3 hInt4 hInt5 hInt6)
  have hBridge8 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt9 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt12 : ((356837046285 : Int) * 1 + (1 : Int) * 274877906944) * (274877906944 : Int) = (631714953229 : Int) * 274877906944 * 1 := by decide +kernel
  have hBridge13 : (q11EdgeS005G011082P04LogDown + (1 : Rat)) = N3.frac (631714953229) (274877906944) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge1 hBridge8).trans (N3.add hInt9 hInt10 hInt11 hInt12)
  have hInt14 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (81959139341 : Int) * 274877906944 * (631714953229 : Int) = (81959139341 : Int) * 274877906944 * (631714953229 : Int) := by decide +kernel
  have hBridge19 : ((q11EdgeS005G011082P04LogDown - (1 : Rat)) / (q11EdgeS005G011082P04LogDown + (1 : Rat))) = N3.frac (81959139341) (631714953229) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge7 hBridge13).trans (N3.div hInt14 hInt17 hInt15 hInt16 hInt18)
  have hBridge20 : logCoordinate q11EdgeS005G011082P04LogDown = ((q11EdgeS005G011082P04LogDown - (1 : Rat)) / (q11EdgeS005G011082P04LogDown + (1 : Rat))) := by simp only [logCoordinate]
  have hBridge21 : logCoordinate q11EdgeS005G011082P04LogDown = N3.frac (81959139341) (631714953229) := hBridge20.trans hBridge19
  have hBridge22 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt23 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (81959139341 : Int) * 631714953229 = (81959139341 : Int) * 631714953229 := by decide +kernel
  have hBridge26 : logCoordinate q11EdgeS005G011082P04LogDown = q11EdgeS005G011082P04LogY := by simpa only [hBridge21, hBridge22] using N3.eq hInt23 hInt24 hInt25
  exact hBridge26
def q11EdgeS005G011082P04LogH0 : Rat := ((35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748 : Rat) / 35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465)
def q11EdgeS005G011082P04LogH1 : Rat := ((29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243 : Rat) / 87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865)
def q11EdgeS005G011082P04LogH2 : Rat := ((44577855568783700973175961673679820467295750664010223213535815714268746848 : Rat) / 220206524103619491000243785579684224350569626847162763939442194552091979265)
def q11EdgeS005G011082P04LogH3 : Rat := ((15975189626876919985523485472277972245851315882079 : Rat) / 110361568231799158251066657643880228110727589651333)
def q11EdgeS005G011082P04LogH4 : Rat := ((4450157308157951318019380 : Rat) / 39507314431178648095117659)
def q11EdgeS005G011082P04LogH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P04LogH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P04LogP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P04LogP1 : Rat := ((6717300521517453914281 : Rat) / 399063782133117657526441)
def q11EdgeS005G011082P04LogP2 : Rat := ((45122126296378658337254259834206728495746961 : Rat) / 159251902210388395744684931665050834214614126481)
def q11EdgeS005G011082P04LogP3 : Rat := ((303098882502640782934861811565749582703338317168138369030360250041 : Rat) / 63551666407970993073663430181727048874623268931360105033028050375784121)
def q11EdgeS005G011082P04LogP4 : Rat := ((2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521 : Rat) / 25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361)
def q11EdgeS005G011082P04LogP5 : Rat := ((13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401 : Rat) / 10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201)
def q11EdgeS005G011082P04LogP6 : Rat := ((91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681 : Rat) / 4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641)
theorem q11EdgeS005G011082P04LogH6_exact : hsum (q11EdgeS005G011082P04LogY ^ 2) 6 0 = q11EdgeS005G011082P04LogH6 := by
  have hBridge1 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge8 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge14 : (0 : Rat) = q11EdgeS005G011082P04LogH6 := by simpa only [hBridge10, hBridge9] using N3.eq hInt11 hInt12 hInt13
  rw [q11HornerZero082_exact]; exact hBridge14
theorem q11EdgeS005G011082P04LogH5_exact : hsum (q11EdgeS005G011082P04LogY ^ 2) 5 1 = q11EdgeS005G011082P04LogH5 := by
  have hBridge1 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge8 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P04LogH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P04LogH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6717300521517453914281 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * 399063782133117657526441 * 1 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (11 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH6)) = q11EdgeS005G011082P04LogH5 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 5 0 q11EdgeS005G011082P04LogH6 q11EdgeS005G011082P04LogH5 q11EdgeS005G011082P04LogH6_exact hBridge32
theorem q11EdgeS005G011082P04LogH4_exact : hsum (q11EdgeS005G011082P04LogY ^ 2) 4 2 = q11EdgeS005G011082P04LogH4 := by
  have hBridge1 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge8 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogH4 = N3.frac (4450157308157951318019380) (39507314431178648095117659) := by simp only [q11EdgeS005G011082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P04LogH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P04LogH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (4389701603464294232790851 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6717300521517453914281 : Int) * (1 : Int) * (4389701603464294232790851 : Int) = (6717300521517453914281 : Int) * 399063782133117657526441 * 11 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH5) = N3.frac (6717300521517453914281) (4389701603464294232790851) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (4389701603464294232790851 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (39507314431178648095117659 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 4389701603464294232790851 + (6717300521517453914281 : Int) * 9) * (39507314431178648095117659 : Int) = (4450157308157951318019380 : Int) * 9 * 4389701603464294232790851 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH5)) = N3.frac (4450157308157951318019380) (39507314431178648095117659) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (39507314431178648095117659 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (39507314431178648095117659 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (4450157308157951318019380 : Int) * 39507314431178648095117659 = (4450157308157951318019380 : Int) * 39507314431178648095117659 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (9 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH5)) = q11EdgeS005G011082P04LogH4 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 4 1 q11EdgeS005G011082P04LogH5 q11EdgeS005G011082P04LogH4 q11EdgeS005G011082P04LogH5_exact hBridge32
theorem q11EdgeS005G011082P04LogH3_exact : hsum (q11EdgeS005G011082P04LogY ^ 2) 3 3 = q11EdgeS005G011082P04LogH3 := by
  have hBridge1 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge8 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogH3 = N3.frac (15975189626876919985523485472277972245851315882079) (110361568231799158251066657643880228110727589651333) := by simp only [q11EdgeS005G011082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P04LogH4 = N3.frac (4450157308157951318019380) (39507314431178648095117659) := by simp only [q11EdgeS005G011082P04LogH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (39507314431178648095117659 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (15765938318828451178723808234840032587246798521619 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6717300521517453914281 : Int) * (4450157308157951318019380 : Int) * (15765938318828451178723808234840032587246798521619 : Int) = (29893044006924115257096748205419951229216765780 : Int) * 399063782133117657526441 * 39507314431178648095117659 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH4) = N3.frac (29893044006924115257096748205419951229216765780) (15765938318828451178723808234840032587246798521619) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (15765938318828451178723808234840032587246798521619 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (110361568231799158251066657643880228110727589651333 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 15765938318828451178723808234840032587246798521619 + (29893044006924115257096748205419951229216765780 : Int) * 7) * (110361568231799158251066657643880228110727589651333 : Int) = (15975189626876919985523485472277972245851315882079 : Int) * 7 * 15765938318828451178723808234840032587246798521619 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH4)) = N3.frac (15975189626876919985523485472277972245851315882079) (110361568231799158251066657643880228110727589651333) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (110361568231799158251066657643880228110727589651333 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (110361568231799158251066657643880228110727589651333 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (15975189626876919985523485472277972245851315882079 : Int) * 110361568231799158251066657643880228110727589651333 = (15975189626876919985523485472277972245851315882079 : Int) * 110361568231799158251066657643880228110727589651333 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (7 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH4)) = q11EdgeS005G011082P04LogH3 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 3 2 q11EdgeS005G011082P04LogH4 q11EdgeS005G011082P04LogH3 q11EdgeS005G011082P04LogH4_exact hBridge32
theorem q11EdgeS005G011082P04LogH2_exact : hsum (q11EdgeS005G011082P04LogY ^ 2) 2 4 = q11EdgeS005G011082P04LogH2 := by
  have hBridge1 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge8 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogH2 = N3.frac (44577855568783700973175961673679820467295750664010223213535815714268746848) (220206524103619491000243785579684224350569626847162763939442194552091979265) := by simp only [q11EdgeS005G011082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P04LogH3 = N3.frac (15975189626876919985523485472277972245851315882079) (110361568231799158251066657643880228110727589651333) := by simp only [q11EdgeS005G011082P04LogH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (110361568231799158251066657643880228110727589651333 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (44041304820723898200048757115936844870113925369432552787888438910418395853 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6717300521517453914281 : Int) * (15975189626876919985523485472277972245851315882079 : Int) * (44041304820723898200048757115936844870113925369432552787888438910418395853 : Int) = (107310149611960554625440911548595119436365058915534085129475360770070199 : Int) * 399063782133117657526441 * 110361568231799158251066657643880228110727589651333 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH3) = N3.frac (107310149611960554625440911548595119436365058915534085129475360770070199) (44041304820723898200048757115936844870113925369432552787888438910418395853) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (44041304820723898200048757115936844870113925369432552787888438910418395853 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (220206524103619491000243785579684224350569626847162763939442194552091979265 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 44041304820723898200048757115936844870113925369432552787888438910418395853 + (107310149611960554625440911548595119436365058915534085129475360770070199 : Int) * 5) * (220206524103619491000243785579684224350569626847162763939442194552091979265 : Int) = (44577855568783700973175961673679820467295750664010223213535815714268746848 : Int) * 5 * 44041304820723898200048757115936844870113925369432552787888438910418395853 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH3)) = N3.frac (44577855568783700973175961673679820467295750664010223213535815714268746848) (220206524103619491000243785579684224350569626847162763939442194552091979265) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (220206524103619491000243785579684224350569626847162763939442194552091979265 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (220206524103619491000243785579684224350569626847162763939442194552091979265 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (44577855568783700973175961673679820467295750664010223213535815714268746848 : Int) * 220206524103619491000243785579684224350569626847162763939442194552091979265 = (44577855568783700973175961673679820467295750664010223213535815714268746848 : Int) * 220206524103619491000243785579684224350569626847162763939442194552091979265 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (5 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH3)) = q11EdgeS005G011082P04LogH2 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 2 3 q11EdgeS005G011082P04LogH3 q11EdgeS005G011082P04LogH2 q11EdgeS005G011082P04LogH3_exact hBridge32
theorem q11EdgeS005G011082P04LogH1_exact : hsum (q11EdgeS005G011082P04LogY ^ 2) 1 5 = q11EdgeS005G011082P04LogH1 := by
  have hBridge1 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge8 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogH1 = N3.frac (29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243) (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865) := by simp only [q11EdgeS005G011082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P04LogH2 = N3.frac (44577855568783700973175961673679820467295750664010223213535815714268746848) (220206524103619491000243785579684224350569626847162763939442194552091979265) := by simp only [q11EdgeS005G011082P04LogH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (220206524103619491000243785579684224350569626847162763939442194552091979265 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6717300521517453914281 : Int) * (44577855568783700973175961673679820467295750664010223213535815714268746848 : Int) * (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) = (299442852460320491737743294078089220364374268510365493069580724024062078679622140728082280936288 : Int) * 399063782133117657526441 * 220206524103619491000243785579684224350569626847162763939442194552091979265 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH2) = N3.frac (299442852460320491737743294078089220364374268510365493069580724024062078679622140728082280936288) (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 + (299442852460320491737743294078089220364374268510365493069580724024062078679622140728082280936288 : Int) * 3) * (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) = (29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243 : Int) * 3 * 87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH2)) = N3.frac (29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243) (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243 : Int) * 87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 = (29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243 : Int) * 87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (3 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH2)) = q11EdgeS005G011082P04LogH1 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 1 4 q11EdgeS005G011082P04LogH2 q11EdgeS005G011082P04LogH1 q11EdgeS005G011082P04LogH2_exact hBridge32
theorem q11EdgeS005G011082P04LogH0_exact : hsum (q11EdgeS005G011082P04LogY ^ 2) 0 6 = q11EdgeS005G011082P04LogH0 := by
  have hBridge1 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge6 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge8 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge7.trans hBridge6
  have hBridge9 : q11EdgeS005G011082P04LogH0 = N3.frac (35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748) (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465) := by simp only [q11EdgeS005G011082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge17 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge10 hBridge11).trans (N3.div hInt12 hInt15 hInt13 hInt14 hInt16)
  have hBridge18 : q11EdgeS005G011082P04LogH1 = N3.frac (29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243) (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865) := by simp only [q11EdgeS005G011082P04LogH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt19 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (6717300521517453914281 : Int) * (29591592305519630701133024164926234741001740473084441039684197486906551643383961240877160868018243 : Int) * (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) = (198775618426398891752747112661351450368115332820115301123695686195687815278116507440320863156446832734454762467666228283 : Int) * 399063782133117657526441 * 87876448359177930628185842612544436561912098613722226639843850288647468694113017300447235761245865 := by decide +kernel
  have hBridge23 : ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH1) = N3.frac (198775618426398891752747112661351450368115332820115301123695686195687815278116507440320863156446832734454762467666228283) (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge8 hBridge18).trans (N3.mul hInt19 hInt20 hInt21 hInt22)
  have hInt24 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) ≠ 0 := by decide +kernel
  have hInt27 : ((1 : Int) * 35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 + (198775618426398891752747112661351450368115332820115301123695686195687815278116507440320863156446832734454762467666228283 : Int) * 1) * (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) = (35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748 : Int) * 1 * 35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 := by decide +kernel
  have hBridge28 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH1)) = N3.frac (35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748) (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge23).trans (N3.add hInt24 hInt25 hInt26 hInt27)
  have hInt29 : (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748 : Int) * 35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 = (35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748 : Int) * 35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 := by decide +kernel
  have hBridge32 : (((1 : Rat) / (1 : Rat)) + ((q11EdgeS005G011082P04LogY ^ 2) * q11EdgeS005G011082P04LogH1)) = q11EdgeS005G011082P04LogH0 := by simpa only [hBridge28, hBridge9] using N3.eq hInt29 hInt30 hInt31
  exact q11HornerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 0 5 q11EdgeS005G011082P04LogH1 q11EdgeS005G011082P04LogH0 q11EdgeS005G011082P04LogH1_exact hBridge32
theorem q11EdgeS005G011082P04LogP0_exact : (q11EdgeS005G011082P04LogY ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P04LogP0 := by
  have hBridge1 : q11EdgeS005G011082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P04LogP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
theorem q11EdgeS005G011082P04LogP1_exact : (q11EdgeS005G011082P04LogY ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P04LogP1 := by
  have hBridge1 : q11EdgeS005G011082P04LogP1 = N3.frac (6717300521517453914281) (399063782133117657526441) := by simp only [q11EdgeS005G011082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P04LogP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P04LogP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge10 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) * (6717300521517453914281 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 1 * 399063782133117657526441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogP0 * (q11EdgeS005G011082P04LogY ^ 2)) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (6717300521517453914281 : Int) * 399063782133117657526441 = (6717300521517453914281 : Int) * 399063782133117657526441 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P04LogP0 * (q11EdgeS005G011082P04LogY ^ 2)) = q11EdgeS005G011082P04LogP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 0 q11EdgeS005G011082P04LogP0 q11EdgeS005G011082P04LogP1 q11EdgeS005G011082P04LogP0_exact hBridge19
theorem q11EdgeS005G011082P04LogP2_exact : (q11EdgeS005G011082P04LogY ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P04LogP2 := by
  have hBridge1 : q11EdgeS005G011082P04LogP2 = N3.frac (45122126296378658337254259834206728495746961) (159251902210388395744684931665050834214614126481) := by simp only [q11EdgeS005G011082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P04LogP1 = N3.frac (6717300521517453914281) (399063782133117657526441) := by simp only [q11EdgeS005G011082P04LogP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge10 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge9.trans hBridge8
  have hInt11 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (159251902210388395744684931665050834214614126481 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (6717300521517453914281 : Int) * (6717300521517453914281 : Int) * (159251902210388395744684931665050834214614126481 : Int) = (45122126296378658337254259834206728495746961 : Int) * 399063782133117657526441 * 399063782133117657526441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogP1 * (q11EdgeS005G011082P04LogY ^ 2)) = N3.frac (45122126296378658337254259834206728495746961) (159251902210388395744684931665050834214614126481) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (159251902210388395744684931665050834214614126481 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (159251902210388395744684931665050834214614126481 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (45122126296378658337254259834206728495746961 : Int) * 159251902210388395744684931665050834214614126481 = (45122126296378658337254259834206728495746961 : Int) * 159251902210388395744684931665050834214614126481 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P04LogP1 * (q11EdgeS005G011082P04LogY ^ 2)) = q11EdgeS005G011082P04LogP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 1 q11EdgeS005G011082P04LogP1 q11EdgeS005G011082P04LogP2 q11EdgeS005G011082P04LogP1_exact hBridge19
theorem q11EdgeS005G011082P04LogP3_exact : (q11EdgeS005G011082P04LogY ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P04LogP3 := by
  have hBridge1 : q11EdgeS005G011082P04LogP3 = N3.frac (303098882502640782934861811565749582703338317168138369030360250041) (63551666407970993073663430181727048874623268931360105033028050375784121) := by simp only [q11EdgeS005G011082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P04LogP2 = N3.frac (45122126296378658337254259834206728495746961) (159251902210388395744684931665050834214614126481) := by simp only [q11EdgeS005G011082P04LogP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge10 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge9.trans hBridge8
  have hInt11 : (159251902210388395744684931665050834214614126481 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (63551666407970993073663430181727048874623268931360105033028050375784121 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (45122126296378658337254259834206728495746961 : Int) * (6717300521517453914281 : Int) * (63551666407970993073663430181727048874623268931360105033028050375784121 : Int) = (303098882502640782934861811565749582703338317168138369030360250041 : Int) * 159251902210388395744684931665050834214614126481 * 399063782133117657526441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogP2 * (q11EdgeS005G011082P04LogY ^ 2)) = N3.frac (303098882502640782934861811565749582703338317168138369030360250041) (63551666407970993073663430181727048874623268931360105033028050375784121) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (63551666407970993073663430181727048874623268931360105033028050375784121 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (63551666407970993073663430181727048874623268931360105033028050375784121 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (303098882502640782934861811565749582703338317168138369030360250041 : Int) * 63551666407970993073663430181727048874623268931360105033028050375784121 = (303098882502640782934861811565749582703338317168138369030360250041 : Int) * 63551666407970993073663430181727048874623268931360105033028050375784121 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P04LogP2 * (q11EdgeS005G011082P04LogY ^ 2)) = q11EdgeS005G011082P04LogP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 2 q11EdgeS005G011082P04LogP2 q11EdgeS005G011082P04LogP3 q11EdgeS005G011082P04LogP2_exact hBridge19
theorem q11EdgeS005G011082P04LogP4_exact : (q11EdgeS005G011082P04LogY ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P04LogP4 := by
  have hBridge1 : q11EdgeS005G011082P04LogP4 = N3.frac (2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521) (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361) := by simp only [q11EdgeS005G011082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P04LogP3 = N3.frac (303098882502640782934861811565749582703338317168138369030360250041) (63551666407970993073663430181727048874623268931360105033028050375784121) := by simp only [q11EdgeS005G011082P04LogP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge10 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge9.trans hBridge8
  have hInt11 : (63551666407970993073663430181727048874623268931360105033028050375784121 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (303098882502640782934861811565749582703338317168138369030360250041 : Int) * (6717300521517453914281 : Int) * (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 : Int) = (2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521 : Int) * 63551666407970993073663430181727048874623268931360105033028050375784121 * 399063782133117657526441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogP3 * (q11EdgeS005G011082P04LogY ^ 2)) = N3.frac (2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521) (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521 : Int) * 25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 = (2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521 : Int) * 25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P04LogP3 * (q11EdgeS005G011082P04LogY ^ 2)) = q11EdgeS005G011082P04LogP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 3 q11EdgeS005G011082P04LogP3 q11EdgeS005G011082P04LogP4 q11EdgeS005G011082P04LogP3_exact hBridge19
theorem q11EdgeS005G011082P04LogP5_exact : (q11EdgeS005G011082P04LogY ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P04LogP5 := by
  have hBridge1 : q11EdgeS005G011082P04LogP5 = N3.frac (13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401) (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201) := by simp only [q11EdgeS005G011082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P04LogP4 = N3.frac (2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521) (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361) := by simp only [q11EdgeS005G011082P04LogP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge10 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge9.trans hBridge8
  have hInt11 : (25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (2036006281506346418249383530342524209097190825316483856712193834690682749272265340735521 : Int) * (6717300521517453914281 : Int) * (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 : Int) = (13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401 : Int) * 25361168357627108406402840580820905212673044332964567572826508019811679276800293593202665443361 * 399063782133117657526441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogP4 * (q11EdgeS005G011082P04LogY ^ 2)) = N3.frac (13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401) (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401 : Int) * 10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 = (13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401 : Int) * 10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P04LogP4 * (q11EdgeS005G011082P04LogY ^ 2)) = q11EdgeS005G011082P04LogP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 4 q11EdgeS005G011082P04LogP4 q11EdgeS005G011082P04LogP5 q11EdgeS005G011082P04LogP4_exact hBridge19
theorem q11EdgeS005G011082P04LogP6_exact : (q11EdgeS005G011082P04LogY ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P04LogP6 := by
  have hBridge1 : q11EdgeS005G011082P04LogP6 = N3.frac (91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681) (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641) := by simp only [q11EdgeS005G011082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : q11EdgeS005G011082P04LogP5 = N3.frac (13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401) (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201) := by simp only [q11EdgeS005G011082P04LogP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge8 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge10 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge9.trans hBridge8
  have hInt11 : (10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (13676466056575392879979230431364965057614626555198182102302124475108182940555789579664253941262086541025875401 : Int) * (6717300521517453914281 : Int) * (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 : Int) = (91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681 : Int) * 10120723764109421750284128159828389611671335237704568137332887951242421192666350055034614954505620760776286923845408201 * 399063782133117657526441 := by decide +kernel
  have hBridge15 : (q11EdgeS005G011082P04LogP5 * (q11EdgeS005G011082P04LogY ^ 2)) = N3.frac (91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681) (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681 : Int) * 4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 = (91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681 : Int) * 4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 := by decide +kernel
  have hBridge19 : (q11EdgeS005G011082P04LogP5 * (q11EdgeS005G011082P04LogY ^ 2)) = q11EdgeS005G011082P04LogP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04LogY ^ 2) 5 q11EdgeS005G011082P04LogP5 q11EdgeS005G011082P04LogP6 q11EdgeS005G011082P04LogP5_exact hBridge19
def q11EdgeS005G011082P04LogPositive : QI := ⟨((143459989235 : Rat) / 549755813888), ((286919978485 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P04LogPositive_exact : logPos q11EdgeS005G011082P04LogArgument q11EdgeS005G011082P04LogK = q11EdgeS005G011082P04LogPositive := by
  refine q11LogPos082_exact q11EdgeS005G011082P04LogArgument q11EdgeS005G011082P04LogK q11EdgeS005G011082P04LogDown q11EdgeS005G011082P04LogUp q11EdgeS005G011082P04LogY q11EdgeS005G011082P04LogH0 q11EdgeS005G011082P04LogP6 q11EdgeS005G011082P04LogPositive
    q11EdgeS005G011082P04LogDown_exact q11EdgeS005G011082P04LogUp_exact q11EdgeS005G011082P04LogY_exact q11EdgeS005G011082P04LogH0_exact q11EdgeS005G011082P04LogP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P04LogDown = N3.frac (356837046285) (274877906944) := by simp only [q11EdgeS005G011082P04LogDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P04LogUp = N3.frac (1427348185141) (1099511627776) := by simp only [q11EdgeS005G011082P04LogUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P04LogY = N3.frac (81959139341) (631714953229) := by simp only [q11EdgeS005G011082P04LogY, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : q11EdgeS005G011082P04LogH0 = N3.frac (35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748) (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465) := by simp only [q11EdgeS005G011082P04LogH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P04LogP6 = N3.frac (91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681) (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641) := by simp only [q11EdgeS005G011082P04LogP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : 0 < (274877906944 : Int) := by decide +kernel
  have hInt11 : (0 : Int) * 274877906944 < (356837046285 : Int) * 1 := by decide +kernel
  have hBridge12 : (0 : Rat) < q11EdgeS005G011082P04LogDown := by simpa only [hBridge1, hBridge4] using N3.lt hInt9 hInt10 hInt11
  have hInt13 : 0 < (1 : Int) := by decide +kernel
  have hInt14 : 0 < (631714953229 : Int) := by decide +kernel
  have hInt15 : (0 : Int) * 631714953229 ≤ (81959139341 : Int) * 1 := by decide +kernel
  have hBridge16 : (0 : Rat) ≤ q11EdgeS005G011082P04LogY := by simpa only [hBridge1, hBridge6] using N3.le hInt13 hInt14 hInt15
  have hInt17 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (81959139341 : Int) * (35267083461065545256487251186466721454809291931466443896982152437250677247867019448135261680518422768824288953592005644748 : Int) * (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 : Int) = (2890459807536147572010580204181693597174148991992605297818519280994731015504551441988074834689107236827616929092694273101559876831068 : Int) * 631714953229 * 35068307842639146364734504073805370004441176598646328595858456751054989432588902940694940817361975936089834191124339416465 := by decide +kernel
  have hBridge21 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0) = N3.frac (2890459807536147572010580204181693597174148991992605297818519280994731015504551441988074834689107236827616929092694273101559876831068) (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge7).trans (N3.mul hInt17 hInt18 hInt19 hInt20)
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (2 : Int) * (2890459807536147572010580204181693597174148991992605297818519280994731015504551441988074834689107236827616929092694273101559876831068 : Int) * (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 : Int) = (5780919615072295144021160408363387194348297983985210595637038561989462031009102883976149669378214473655233858185388546203119753662136 : Int) * 1 * 22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 := by decide +kernel
  have hBridge26 : ((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) = N3.frac (5780919615072295144021160408363387194348297983985210595637038561989462031009102883976149669378214473655233858185388546203119753662136) (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge21).trans (N3.mul hInt22 hInt23 hInt24 hInt25)
  have hInt27 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (2551379388665573832561456517089768506872147151178105305687250743033370371203867990674392569172202461877743562717887610518674460379376939185712940835937789 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (81959139341 : Int) * (91868932574349642962970344489517604947353399259202663089872282472582720688865539186569086064369977199261848843573591040552040501681 : Int) * (2551379388665573832561456517089768506872147151178105305687250743033370371203867990674392569172202461877743562717887610518674460379376939185712940835937789 : Int) = (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221 : Int) * 631714953229 * 4038814303230028745451874612158007949968477840725299216023397221316071027880968531212923141815265947016529876016884895410743616401805595742641 := by decide +kernel
  have hBridge31 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) = N3.frac (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221) (2551379388665573832561456517089768506872147151178105305687250743033370371203867990674392569172202461877743562717887610518674460379376939185712940835937789) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge8).trans (N3.mul hInt27 hInt28 hInt29 hInt30)
  have hInt32 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (631714953229 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt35 : (81959139341 : Int) * (81959139341 : Int) * (399063782133117657526441 : Int) = (6717300521517453914281 : Int) * 631714953229 * 631714953229 := by decide +kernel
  have hBridge36 : (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) = N3.frac (6717300521517453914281) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge6 hBridge6).trans (N3.mul hInt32 hInt33 hInt34 hInt35)
  have hBridge37 : (q11EdgeS005G011082P04LogY ^ 2) = (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogY) := pow_two q11EdgeS005G011082P04LogY
  have hBridge38 : (q11EdgeS005G011082P04LogY ^ 2) = N3.frac (6717300521517453914281) (399063782133117657526441) := hBridge37.trans hBridge36
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt42 : ((1 : Int) * 399063782133117657526441 - (6717300521517453914281 : Int) * 1) * (399063782133117657526441 : Int) = (392346481611600203612160 : Int) * 1 * 399063782133117657526441 := by decide +kernel
  have hBridge43 : ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2)) = N3.frac (392346481611600203612160) (399063782133117657526441) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge2 hBridge38).trans (N3.sub hInt39 hInt40 hInt41 hInt42)
  have hInt44 : (2551379388665573832561456517089768506872147151178105305687250743033370371203867990674392569172202461877743562717887610518674460379376939185712940835937789 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (399063782133117657526441 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (2508432915281138238965663366986650323033301557158810227072097237791802199857466405644879999343715633665354344976467667926134675328349064158500434361712640 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (392346481611600203612160 : Int) ≠ 0 := by decide +kernel
  have hInt48 : (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221 : Int) * 399063782133117657526441 * (2508432915281138238965663366986650323033301557158810227072097237791802199857466405644879999343715633665354344976467667926134675328349064158500434361712640 : Int) = (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221 : Int) * 2551379388665573832561456517089768506872147151178105305687250743033370371203867990674392569172202461877743562717887610518674460379376939185712940835937789 * (392346481611600203612160 : Int) := by decide +kernel
  have hBridge49 : ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))) = N3.frac (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221) (2508432915281138238965663366986650323033301557158810227072097237791802199857466405644879999343715633665354344976467667926134675328349064158500434361712640) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge31 hBridge43).trans (N3.div hInt44 hInt47 hInt45 hInt46 hInt48)
  have hInt50 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (2508432915281138238965663366986650323033301557158810227072097237791802199857466405644879999343715633665354344976467667926134675328349064158500434361712640 : Int) ≠ 0 := by decide +kernel
  have hInt52 : (1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 : Int) ≠ 0 := by decide +kernel
  have hInt53 : (2 : Int) * (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221 : Int) * (1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 : Int) = (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221 : Int) * 1 * 2508432915281138238965663366986650323033301557158810227072097237791802199857466405644879999343715633665354344976467667926134675328349064158500434361712640 := by decide +kernel
  have hBridge54 : ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2)))) = N3.frac (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221) (1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge49).trans (N3.mul hInt50 hInt51 hInt52 hInt53)
  have hInt55 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge56 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt55
  have hBridge57 : L2.lo = N3.frac (693147180559945309417) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge58 : L2.hi = N3.frac (693147180559945309418) (1000000000000000000000) := by simp only [L2, hBridge56, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge59 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge60 : (q11EdgeS005G011082P04LogK : Rat) = (0 : Rat) := by simp only [q11EdgeS005G011082P04LogK, Int.cast_ofNat, Int.cast_zero]
  have hBridge61 : (q11EdgeS005G011082P04LogK : Rat) = N3.frac (0) (1) := hBridge60.trans hBridge59
  have hInt62 : 0 < (1 : Int) := by decide +kernel
  have hInt63 : 0 < (1 : Int) := by decide +kernel
  have hInt64 : (0 : Int) * 1 ≤ (0 : Int) * 1 := by decide +kernel
  have hBridge65 : (0 : Rat) ≤ (q11EdgeS005G011082P04LogK : Rat) := by simpa only [hBridge1, hBridge61] using N3.le hInt62 hInt63 hInt64
  have hInt66 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt67 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt68 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt69 : ((1427348185141 : Int) * 274877906944 - (356837046285 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 274877906944 := by decide +kernel
  have hBridge70 : (q11EdgeS005G011082P04LogUp - q11EdgeS005G011082P04LogDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt66 hInt67 hInt68 hInt69)
  have hInt71 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt72 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt73 : (1427348185140 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (356837046285 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1 : Int) * 274877906944 * (1427348185140 : Int) = (1 : Int) * 1099511627776 * (356837046285 : Int) := by decide +kernel
  have hBridge76 : ((q11EdgeS005G011082P04LogUp - q11EdgeS005G011082P04LogDown) / q11EdgeS005G011082P04LogDown) = N3.frac (1) (1427348185140) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge70 hBridge4).trans (N3.div hInt71 hInt74 hInt72 hInt73 hInt75)
  have hInt77 : (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 : Int) ≠ 0 := by decide +kernel
  have hInt78 : (1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 : Int) ≠ 0 := by decide +kernel
  have hInt79 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt80 : ((5780919615072295144021160408363387194348297983985210595637038561989462031009102883976149669378214473655233858185388546203119753662136 : Int) * 1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 - (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221 : Int) * 22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485) * (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) = (75604115713364058279242110246850805481548684987643864376205151511509334745706421248466837988752983012332029919471457356178491966742248108258295315098562741 : Int) * 22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 * 1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 := by decide +kernel
  have hBridge81 : (((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) = N3.frac (75604115713364058279242110246850805481548684987643864376205151511509334745706421248466837988752983012332029919471457356178491966742248108258295315098562741) (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge26 hBridge54).trans (N3.sub hInt77 hInt78 hInt79 hInt80)
  have hInt82 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt83 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt84 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt85 : (0 : Int) * (693147180559945309417 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge86 : ((q11EdgeS005G011082P04LogK : Rat) * L2.lo) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge57).trans (N3.mul hInt82 hInt83 hInt84 hInt85)
  have hInt87 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt90 : ((75604115713364058279242110246850805481548684987643864376205151511509334745706421248466837988752983012332029919471457356178491966742248108258295315098562741 : Int) * 1 + (0 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) * (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) = (75604115713364058279242110246850805481548684987643864376205151511509334745706421248466837988752983012332029919471457356178491966742248108258295315098562741 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 * 1 := by decide +kernel
  have hBridge91 : ((((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) + ((q11EdgeS005G011082P04LogK : Rat) * L2.lo)) = N3.frac (75604115713364058279242110246850805481548684987643864376205151511509334745706421248466837988752983012332029919471457356178491966742248108258295315098562741) (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge81 hBridge86).trans (N3.add hInt87 hInt88 hInt89 hInt90)
  have hInt92 : (22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt95 : ((5780919615072295144021160408363387194348297983985210595637038561989462031009102883976149669378214473655233858185388546203119753662136 : Int) * 1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 + (7529498645970056230055686567267144897752728219054997240741120005064119217087614233405111520472720256651294791715727660480353869039148623732221 : Int) * 22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485) * (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) = (75604115716842686653680276225136532675626105930405624813408560236731732188046044326761315764586144534790426678044355549951158145884171595754381979262848843 : Int) * 22153174448632962237722742615986469276404597397295594773645290249596821945814988069565525099196743659630013099188477121395708627515485 * 1254216457640569119482831683493325161516650778579405113536048618895901099928733202822439999671857816832677172488233833963067337664174532079250217180856320 := by decide +kernel
  have hBridge96 : (((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) = N3.frac (75604115716842686653680276225136532675626105930405624813408560236731732188046044326761315764586144534790426678044355549951158145884171595754381979262848843) (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge26 hBridge54).trans (N3.add hInt92 hInt93 hInt94 hInt95)
  have hInt97 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1427348185140 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt100 : ((75604115716842686653680276225136532675626105930405624813408560236731732188046044326761315764586144534790426678044355549951158145884171595754381979262848843 : Int) * 1427348185140 + (1 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) * (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) = (75604115717045667261167127221869593277335092324689713411350813673313438949275795851972644741280361288348009973805008908289432521087241015338219960721149771 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 * 1427348185140 := by decide +kernel
  have hBridge101 : ((((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) + ((q11EdgeS005G011082P04LogUp - q11EdgeS005G011082P04LogDown) / q11EdgeS005G011082P04LogDown)) = N3.frac (75604115717045667261167127221869593277335092324689713411350813673313438949275795851972644741280361288348009973805008908289432521087241015338219960721149771) (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge96 hBridge76).trans (N3.add hInt97 hInt98 hInt99 hInt100)
  have hInt102 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt105 : (0 : Int) * (693147180559945309418 : Int) * (1 : Int) = (0 : Int) * 1 * 1000000000000000000000 := by decide +kernel
  have hBridge106 : ((q11EdgeS005G011082P04LogK : Rat) * L2.hi) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge61 hBridge58).trans (N3.mul hInt102 hInt103 hInt104 hInt105)
  have hInt107 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) ≠ 0 := by decide +kernel
  have hInt110 : ((75604115717045667261167127221869593277335092324689713411350813673313438949275795851972644741280361288348009973805008908289432521087241015338219960721149771 : Int) * 1 + (0 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) * (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Int) = (75604115717045667261167127221869593277335092324689713411350813673313438949275795851972644741280361288348009973805008908289432521087241015338219960721149771 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 * 1 := by decide +kernel
  have hBridge111 : (((((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) + ((q11EdgeS005G011082P04LogUp - q11EdgeS005G011082P04LogDown) / q11EdgeS005G011082P04LogDown)) + ((q11EdgeS005G011082P04LogK : Rat) * L2.hi)) = N3.frac (75604115717045667261167127221869593277335092324689713411350813673313438949275795851972644741280361288348009973805008908289432521087241015338219960721149771) (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge101 hBridge106).trans (N3.add hInt107 hInt108 hInt109 hInt110)
  have hInt112 : 0 < (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Nat) := by decide +kernel
  have hInt113 : (286919978470 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 ≤ (75604115713364058279242110246850805481548684987643864376205151511509334745706421248466837988752983012332029919471457356178491966742248108258295315098562741 : Int) * 1099511627776 := by decide +kernel
  have hInt114 : (75604115713364058279242110246850805481548684987643864376205151511509334745706421248466837988752983012332029919471457356178491966742248108258295315098562741 : Int) * 1099511627776 < ((286919978470 : Int)+1) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 := by decide +kernel
  have hBridge115 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) + ((q11EdgeS005G011082P04LogK : Rat) * L2.lo))) = N3.frac (286919978470) 1099511627776 := root129_rdn_cert (286919978470 : Int) hInt112 hBridge91 hInt113 hInt114
  have hInt116 : 0 < (289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 : Nat) := by decide +kernel
  have hInt117 : ((286919978485 : Int)-1) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 < (75604115717045667261167127221869593277335092324689713411350813673313438949275795851972644741280361288348009973805008908289432521087241015338219960721149771 : Int) * 1099511627776 := by decide +kernel
  have hInt118 : (75604115717045667261167127221869593277335092324689713411350813673313438949275795851972644741280361288348009973805008908289432521087241015338219960721149771 : Int) * 1099511627776 ≤ (286919978485 : Int) * 289724001714971466600534118886958112310346329851842581226827230964953154083537369851983639924199155688348426844782015645468555000424316910306800168777809920 := by decide +kernel
  have hBridge119 : (rup (((((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) + ((q11EdgeS005G011082P04LogUp - q11EdgeS005G011082P04LogDown) / q11EdgeS005G011082P04LogDown)) + ((q11EdgeS005G011082P04LogK : Rat) * L2.hi))) = N3.frac (286919978485) 1099511627776 := root129_rup_cert (286919978485 : Int) hInt116 hBridge111 hInt117 hInt118
  have hBridge120 : q11EdgeS005G011082P04LogPositive.lo = N3.frac (143459989235) (549755813888) := by simp only [q11EdgeS005G011082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge121 : q11EdgeS005G011082P04LogPositive.hi = N3.frac (286919978485) (1099511627776) := by simp only [q11EdgeS005G011082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt122 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt123 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt124 : (286919978470 : Int) * 549755813888 = (143459989235 : Int) * 1099511627776 := by decide +kernel
  have hBridge125 : (rdn ((((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) - ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) + ((q11EdgeS005G011082P04LogK : Rat) * L2.lo))) = q11EdgeS005G011082P04LogPositive.lo := by simpa only [hBridge115, hBridge120] using N3.eq hInt122 hInt123 hInt124
  have hInt126 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt127 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt128 : (286919978485 : Int) * 1099511627776 = (286919978485 : Int) * 1099511627776 := by decide +kernel
  have hBridge129 : (rup (((((2 : Rat) * (q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogH0)) + ((2 : Rat) * ((q11EdgeS005G011082P04LogY * q11EdgeS005G011082P04LogP6) / ((1 : Rat) - (q11EdgeS005G011082P04LogY ^ 2))))) + ((q11EdgeS005G011082P04LogUp - q11EdgeS005G011082P04LogDown) / q11EdgeS005G011082P04LogDown)) + ((q11EdgeS005G011082P04LogK : Rat) * L2.hi))) = q11EdgeS005G011082P04LogPositive.hi := by simpa only [hBridge119, hBridge121] using N3.eq hInt126 hInt127 hInt128
  simp only [q11QIFields082, q11LogPosFinish082, rnd, add, smul,
    if_neg (not_le_of_gt hBridge12), if_pos hBridge65, abs_of_nonneg hBridge16]
  exact ⟨hBridge125, hBridge129⟩
def q11EdgeS005G011082P04LogValue : QI := ⟨((143459989235 : Rat) / 549755813888), ((286919978485 : Rat) / 1099511627776)⟩
theorem q11EdgeS005G011082P04LogValue_exact : logI q11EdgeS005G011082P04LogArgument = q11EdgeS005G011082P04LogValue := by
  refine q11LogI082_exact q11EdgeS005G011082P04LogArgument q11EdgeS005G011082P04LogK q11EdgeS005G011082P04LogPositive q11EdgeS005G011082P04LogValue q11EdgeS005G011082P04LogK_exact q11EdgeS005G011082P04LogPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P04LogArgument = N3.frac (737804234797200776204241700849011826457801) (568343690507555038615793327924970025000000) := by simp only [q11EdgeS005G011082P04LogArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (568343690507555038615793327924970025000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 568343690507555038615793327924970025000000 < (737804234797200776204241700849011826457801 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) < q11EdgeS005G011082P04LogArgument := by simpa only [hBridge1, hBridge4] using N3.lt hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P04LogPositive.lo = N3.frac (143459989235) (549755813888) := by simp only [q11EdgeS005G011082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge10 : q11EdgeS005G011082P04LogPositive.hi = N3.frac (286919978485) (1099511627776) := by simp only [q11EdgeS005G011082P04LogPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : q11EdgeS005G011082P04LogValue.lo = N3.frac (143459989235) (549755813888) := by simp only [q11EdgeS005G011082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge12 : q11EdgeS005G011082P04LogValue.hi = N3.frac (286919978485) (1099511627776) := by simp only [q11EdgeS005G011082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt13 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (143459989235 : Int) * 549755813888 = (143459989235 : Int) * 549755813888 := by decide +kernel
  have hBridge16 : q11EdgeS005G011082P04LogPositive.lo = q11EdgeS005G011082P04LogValue.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (286919978485 : Int) * 1099511627776 = (286919978485 : Int) * 1099511627776 := by decide +kernel
  have hBridge20 : q11EdgeS005G011082P04LogPositive.hi = q11EdgeS005G011082P04LogValue.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, if_neg (not_le_of_gt hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
def q11EdgeS005G011082P04AtanMagnitude : Rat := ((120289567878012376099 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P04AtanReduced : Rat := ((120289567878012376099 : Rat) / 850490831612500000000)
def q11EdgeS005G011082P04AtanRatio : Rat := ((-369332560100450495604 : Rat) / 3522252894328012376099)
def q11EdgeS005G011082P04AtanDown : Rat := ((-1801428023 : Rat) / 17179869184)
def q11EdgeS005G011082P04AtanUp : Rat := ((-115291393471 : Rat) / 1099511627776)
def q11EdgeS005G011082P04AtanIndex : Nat := 1
theorem q11EdgeS005G011082P04AtanMagnitude_exact : q11AtanMagnitude082 q11EdgeS005G011082P04AtanArgument = q11EdgeS005G011082P04AtanMagnitude := by
  have hBridge1 : q11EdgeS005G011082P04AtanArgument = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt3 : 0 < (1 : Int) := by decide +kernel
  have hInt4 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt5 : (0 : Int) * 850490831612500000000 ≤ (120289567878012376099 : Int) * 1 := by decide +kernel
  have hBridge6 : (0 : Rat) ≤ q11EdgeS005G011082P04AtanArgument := by simpa only [hBridge2, hBridge1] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P04AtanMagnitude = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (120289567878012376099 : Int) * 850490831612500000000 = (120289567878012376099 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P04AtanArgument = q11EdgeS005G011082P04AtanMagnitude := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanMagnitude082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P04AtanReduced_exact : q11AtanPArg082 q11EdgeS005G011082P04AtanMagnitude = q11EdgeS005G011082P04AtanReduced := by
  have hBridge1 : q11EdgeS005G011082P04AtanMagnitude = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt4 : 0 < (1 : Int) := by decide +kernel
  have hInt5 : (120289567878012376099 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge6 : q11EdgeS005G011082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge1, hBridge2] using N3.le hInt3 hInt4 hInt5
  have hBridge7 : q11EdgeS005G011082P04AtanReduced = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt8 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (120289567878012376099 : Int) * 850490831612500000000 = (120289567878012376099 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P04AtanMagnitude = q11EdgeS005G011082P04AtanReduced := by simpa only [hBridge1, hBridge7] using N3.eq hInt8 hInt9 hInt10
  simp only [q11AtanPArg082, if_neg (not_lt_of_ge hBridge6)]; exact hBridge11
theorem q11EdgeS005G011082P04AtanIndex_exact : atIdx q11EdgeS005G011082P04AtanReduced = q11EdgeS005G011082P04AtanIndex := by
  have hBridge1 : q11EdgeS005G011082P04AtanReduced = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1 : Int) * 1 * (8 : Int) = (1 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge9 : ((1 : Rat) / (8 : Rat)) = N3.frac (1) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge2 hBridge3).trans (N3.div hInt4 hInt7 hInt5 hInt6 hInt8)
  have hInt10 : 0 < (8 : Int) := by decide +kernel
  have hInt11 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt12 : (1 : Int) * 850490831612500000000 ≤ (120289567878012376099 : Int) * 8 := by decide +kernel
  have hBridge13 : ((1 : Rat) / (8 : Rat)) ≤ q11EdgeS005G011082P04AtanReduced := by simpa only [hBridge9, hBridge1] using N3.le hInt10 hInt11 hInt12
  have hBridge14 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hBridge15 : (8 : Rat) = N3.frac (8) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (8 : Int)
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt18 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (8 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3 : Int) * 1 * (8 : Int) = (3 : Int) * 1 * (8 : Int) := by decide +kernel
  have hBridge21 : ((3 : Rat) / (8 : Rat)) = N3.frac (3) (8) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge14 hBridge15).trans (N3.div hInt16 hInt19 hInt17 hInt18 hInt20)
  have hInt22 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt23 : 0 < (8 : Int) := by decide +kernel
  have hInt24 : (120289567878012376099 : Int) * 8 < (3 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge25 : q11EdgeS005G011082P04AtanReduced < ((3 : Rat) / (8 : Rat)) := by simpa only [hBridge1, hBridge21] using N3.lt hInt22 hInt23 hInt24
  simp only [atIdx, if_neg (not_lt_of_ge hBridge13), if_pos hBridge25, q11EdgeS005G011082P04AtanIndex]
theorem q11EdgeS005G011082P04AtanRatio_exact : (q11EdgeS005G011082P04AtanReduced - (q11EdgeS005G011082P04AtanIndex : Rat) / 4) / (1 + q11EdgeS005G011082P04AtanReduced * ((q11EdgeS005G011082P04AtanIndex : Rat) / 4)) = q11EdgeS005G011082P04AtanRatio := by
  have hBridge1 : q11EdgeS005G011082P04AtanReduced = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanReduced, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (q11EdgeS005G011082P04AtanIndex : Rat) = (1 : Rat) := by simp only [q11EdgeS005G011082P04AtanIndex, Nat.cast_one]
  have hBridge4 : (q11EdgeS005G011082P04AtanIndex : Rat) = N3.frac (1) (1) := hBridge3.trans hBridge2
  have hBridge5 : (4 : Rat) = N3.frac (4) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (4 : Int)
  have hInt6 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt7 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt10 : (1 : Int) * 1 * (4 : Int) = (1 : Int) * 1 * (4 : Int) := by decide +kernel
  have hBridge11 : ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat)) = N3.frac (1) (4) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge4 hBridge5).trans (N3.div hInt6 hInt9 hInt7 hInt8 hInt10)
  have hInt12 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt15 : ((120289567878012376099 : Int) * 4 - (1 : Int) * 850490831612500000000) * (850490831612500000000 : Int) = (-92333140025112623901 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge16 : (q11EdgeS005G011082P04AtanReduced - ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (-92333140025112623901) (850490831612500000000) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge1 hBridge11).trans (N3.sub hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt18 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (4 : Int) ≠ 0 := by decide +kernel
  have hInt20 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt21 : (120289567878012376099 : Int) * (1 : Int) * (3401963326450000000000 : Int) = (120289567878012376099 : Int) * 850490831612500000000 * 4 := by decide +kernel
  have hBridge22 : (q11EdgeS005G011082P04AtanReduced * ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat))) = N3.frac (120289567878012376099) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge11).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hInt23 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt24 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt25 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt26 : ((1 : Int) * 3401963326450000000000 + (120289567878012376099 : Int) * 1) * (3401963326450000000000 : Int) = (3522252894328012376099 : Int) * 1 * 3401963326450000000000 := by decide +kernel
  have hBridge27 : ((1 : Rat) + (q11EdgeS005G011082P04AtanReduced * ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat)))) = N3.frac (3522252894328012376099) (3401963326450000000000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge17 hBridge22).trans (N3.add hInt23 hInt24 hInt25 hInt26)
  have hInt28 : (850490831612500000000 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (3401963326450000000000 : Int) ≠ 0 := by decide +kernel
  have hInt30 : (3522252894328012376099 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (3522252894328012376099 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (-92333140025112623901 : Int) * 3401963326450000000000 * (3522252894328012376099 : Int) = (-369332560100450495604 : Int) * 850490831612500000000 * (3522252894328012376099 : Int) := by decide +kernel
  have hBridge33 : ((q11EdgeS005G011082P04AtanReduced - ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P04AtanReduced * ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat))))) = N3.frac (-369332560100450495604) (3522252894328012376099) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge16 hBridge27).trans (N3.div hInt28 hInt31 hInt29 hInt30 hInt32)
  have hBridge34 : q11EdgeS005G011082P04AtanRatio = N3.frac (-369332560100450495604) (3522252894328012376099) := by simp only [q11EdgeS005G011082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt35 : (3522252894328012376099 : Int) ≠ 0 := by decide +kernel
  have hInt36 : (3522252894328012376099 : Int) ≠ 0 := by decide +kernel
  have hInt37 : (-369332560100450495604 : Int) * 3522252894328012376099 = (-369332560100450495604 : Int) * 3522252894328012376099 := by decide +kernel
  have hBridge38 : ((q11EdgeS005G011082P04AtanReduced - ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat))) / ((1 : Rat) + (q11EdgeS005G011082P04AtanReduced * ((q11EdgeS005G011082P04AtanIndex : Rat) / (4 : Rat))))) = q11EdgeS005G011082P04AtanRatio := by simpa only [hBridge33, hBridge34] using N3.eq hInt35 hInt36 hInt37
  exact hBridge38
theorem q11EdgeS005G011082P04AtanDown_exact : rdn q11EdgeS005G011082P04AtanRatio = q11EdgeS005G011082P04AtanDown := by
  have hBridge1 : q11EdgeS005G011082P04AtanRatio = N3.frac (-369332560100450495604) (3522252894328012376099) := by simp only [q11EdgeS005G011082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3522252894328012376099 : Nat) := by decide +kernel
  have hInt3 : (-115291393472 : Int) * 3522252894328012376099 ≤ (-369332560100450495604 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-369332560100450495604 : Int) * 1099511627776 < ((-115291393472 : Int)+1) * 3522252894328012376099 := by decide +kernel
  have hBridge5 : (rdn q11EdgeS005G011082P04AtanRatio) = N3.frac (-115291393472) 1099511627776 := root129_rdn_cert (-115291393472 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-115291393472 : Int) * 17179869184 = (-1801428023 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rdn q11EdgeS005G011082P04AtanRatio) = q11EdgeS005G011082P04AtanDown := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
theorem q11EdgeS005G011082P04AtanUp_exact : rup q11EdgeS005G011082P04AtanRatio = q11EdgeS005G011082P04AtanUp := by
  have hBridge1 : q11EdgeS005G011082P04AtanRatio = N3.frac (-369332560100450495604) (3522252894328012376099) := by simp only [q11EdgeS005G011082P04AtanRatio, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : 0 < (3522252894328012376099 : Nat) := by decide +kernel
  have hInt3 : ((-115291393471 : Int)-1) * 3522252894328012376099 < (-369332560100450495604 : Int) * 1099511627776 := by decide +kernel
  have hInt4 : (-369332560100450495604 : Int) * 1099511627776 ≤ (-115291393471 : Int) * 3522252894328012376099 := by decide +kernel
  have hBridge5 : (rup q11EdgeS005G011082P04AtanRatio) = N3.frac (-115291393471) 1099511627776 := root129_rup_cert (-115291393471 : Int) hInt2 hBridge1 hInt3 hInt4
  have hBridge6 : q11EdgeS005G011082P04AtanUp = N3.frac (-115291393471) (1099511627776) := by simp only [q11EdgeS005G011082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt7 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt8 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt9 : (-115291393471 : Int) * 1099511627776 = (-115291393471 : Int) * 1099511627776 := by decide +kernel
  have hBridge10 : (rup q11EdgeS005G011082P04AtanRatio) = q11EdgeS005G011082P04AtanUp := by simpa only [hBridge5, hBridge6] using N3.eq hInt7 hInt8 hInt9
  exact hBridge10
def q11EdgeS005G011082P04AtanH0 : Rat := ((7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773 : Rat) / (3465 * 2 ^ 340))
def q11EdgeS005G011082P04AtanH1 : Rat := ((8707404841257087468424664632107132286931816031716439881704795156004307058281847568123 : Rat) / (3465 * 2 ^ 272))
def q11EdgeS005G011082P04AtanH2 : Rat := ((17678982472435206546961232531551728088021233139151233459165311733 : Rat) / (3465 * 2 ^ 204))
def q11EdgeS005G011082P04AtanH3 : Rat := ((8551029377827395911035502043350866253674399 : Rat) / (693 * 2 ^ 136))
def q11EdgeS005G011082P04AtanH4 : Rat := ((3217420670674433887655 : Rat) / (99 * 2 ^ 68))
def q11EdgeS005G011082P04AtanH5 : Rat := ((1 : Rat) / 11)
def q11EdgeS005G011082P04AtanH6 : Rat := ((0 : Rat) / 1)
def q11EdgeS005G011082P04AtanP0 : Rat := ((1 : Rat) / 1)
def q11EdgeS005G011082P04AtanP1 : Rat := ((3245142922049688529 : Rat) / (1 * 2 ^ 68))
def q11EdgeS005G011082P04AtanP2 : Rat := ((10530952584529190840380352425914183841 : Rat) / (1 * 2 ^ 136))
def q11EdgeS005G011082P04AtanP3 : Rat := ((34174446242125777900941536113239716583573180677294859889 : Rat) / (1 * 2 ^ 204))
def q11EdgeS005G011082P04AtanP4 : Rat := ((110900962337602044352145250790565749404935787685365237587476060945145513281 : Rat) / (1 * 2 ^ 272))
def q11EdgeS005G011082P04AtanP5 : Rat := ((359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649 : Rat) / (1 * 2 ^ 340))
def q11EdgeS005G011082P04AtanP6 : Rat := ((1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321 : Rat) / (1 * 2 ^ 408))
theorem q11EdgeS005G011082P04AtanH6_exact : hsum (-q11EdgeS005G011082P04AtanDown ^ 2) 6 0 = q11EdgeS005G011082P04AtanH6 := by
  have hBridge1 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge8 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (-3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hInt12 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (0 : Int) * 1 = (0 : Int) * 1 := by decide +kernel
  have hBridge15 : (0 : Rat) = q11EdgeS005G011082P04AtanH6 := by simpa only [hBridge11, hBridge10] using N3.eq hInt12 hInt13 hInt14
  rw [q11HornerZero082_exact]; exact hBridge15
theorem q11EdgeS005G011082P04AtanH5_exact : hsum (-q11EdgeS005G011082P04AtanDown ^ 2) 5 1 = q11EdgeS005G011082P04AtanH5 := by
  have hBridge1 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge8 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (-3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (11 : Rat) = N3.frac (11) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (11 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (11 : Int) = (1 : Int) * 1 * (11 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (11 : Rat)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P04AtanH6 = N3.frac (0) (1) := by simp only [q11EdgeS005G011082P04AtanH6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (-3245142922049688529 : Int) * (0 : Int) * (1 : Int) = (0 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 1 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH6) = N3.frac (0) (1) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt28 : ((1 : Int) * 1 + (0 : Int) * 11) * (11 : Int) = (1 : Int) * 11 * 1 := by decide +kernel
  have hBridge29 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH6)) = N3.frac (1) (11) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt31 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1 : Int) * 11 = (1 : Int) * 11 := by decide +kernel
  have hBridge33 : (((1 : Rat) / (11 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH6)) = q11EdgeS005G011082P04AtanH5 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P04AtanDown ^ 2) 5 0 q11EdgeS005G011082P04AtanH6 q11EdgeS005G011082P04AtanH5 q11EdgeS005G011082P04AtanH6_exact hBridge33
private theorem root158SharedFracBridge_f215e30bba7b3011 : q11EdgeS005G011082P04AtanH4 = N3.frac (3217420670674433887655) (((99 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanH4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanH4_exact : hsum (-q11EdgeS005G011082P04AtanDown ^ 2) 4 2 = q11EdgeS005G011082P04AtanH4 := by
  have hBridge1 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge8 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (-3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P04AtanH4 = N3.frac (3217420670674433887655) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f215e30bba7b3011
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (9 : Rat) = N3.frac (9) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (9 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (9 : Int) = (1 : Int) * 1 * (9 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (9 : Rat)) = N3.frac (1) (9) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P04AtanH5 = N3.frac (1) (11) := by simp only [q11EdgeS005G011082P04AtanH5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (11 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt23 : (-3245142922049688529 : Int) * (1 : Int) * (((11 * 2 ^ 68 : Nat) : Int) : Int) = (-3245142922049688529 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * 11 := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH5) = N3.frac (-3245142922049688529) (((11 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (9 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((11 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 11 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 10)
  have hInt27 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt28 : ((1 : Int) * ((11 * 2 ^ 68 : Nat) : Int) + (-3245142922049688529 : Int) * 9) * (((99 * 2 ^ 68 : Nat) : Int) : Int) = (3217420670674433887655 : Int) * 9 * ((11 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH5)) = N3.frac (3217420670674433887655) (((99 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt31 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt32 : (3217420670674433887655 : Int) * ((99 * 2 ^ 68 : Nat) : Int) = (3217420670674433887655 : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (9 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH5)) = q11EdgeS005G011082P04AtanH4 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P04AtanDown ^ 2) 4 1 q11EdgeS005G011082P04AtanH5 q11EdgeS005G011082P04AtanH4 q11EdgeS005G011082P04AtanH5_exact hBridge33
private theorem root158SharedFracBridge_6119f6a0cd304ffa : q11EdgeS005G011082P04AtanH3 = N3.frac (8551029377827395911035502043350866253674399) (((693 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanH3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanH3_exact : hsum (-q11EdgeS005G011082P04AtanDown ^ 2) 3 3 = q11EdgeS005G011082P04AtanH3 := by
  have hBridge1 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge8 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (-3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P04AtanH3 = N3.frac (8551029377827395911035502043350866253674399) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_6119f6a0cd304ffa
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (7 : Rat) = N3.frac (7) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (7 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (7 : Int) = (1 : Int) * 1 * (7 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (7 : Rat)) = N3.frac (1) (7) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P04AtanH4 = N3.frac (3217420670674433887655) (((99 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_f215e30bba7b3011
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((99 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt22 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt23 : (-3245142922049688529 : Int) * (3217420670674433887655 : Int) * (((99 * 2 ^ 136 : Nat) : Int) : Int) = (-10440989916695500997180572485695328209495 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((99 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH4) = N3.frac (-10440989916695500997180572485695328209495) (((99 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (7 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((99 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 99 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 98)
  have hInt27 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt28 : ((1 : Int) * ((99 * 2 ^ 136 : Nat) : Int) + (-10440989916695500997180572485695328209495 : Int) * 7) * (((693 * 2 ^ 136 : Nat) : Int) : Int) = (8551029377827395911035502043350866253674399 : Int) * 7 * ((99 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH4)) = N3.frac (8551029377827395911035502043350866253674399) (((693 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt31 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt32 : (8551029377827395911035502043350866253674399 : Int) * ((693 * 2 ^ 136 : Nat) : Int) = (8551029377827395911035502043350866253674399 : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (7 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH4)) = q11EdgeS005G011082P04AtanH3 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P04AtanDown ^ 2) 3 2 q11EdgeS005G011082P04AtanH4 q11EdgeS005G011082P04AtanH3 q11EdgeS005G011082P04AtanH4_exact hBridge33
private theorem root158SharedFracBridge_f61e9da3d4ad75a4 : q11EdgeS005G011082P04AtanH2 = N3.frac (17678982472435206546961232531551728088021233139151233459165311733) (((3465 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanH2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanH2_exact : hsum (-q11EdgeS005G011082P04AtanDown ^ 2) 2 4 = q11EdgeS005G011082P04AtanH2 := by
  have hBridge1 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge8 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (-3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P04AtanH2 = N3.frac (17678982472435206546961232531551728088021233139151233459165311733) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_f61e9da3d4ad75a4
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (5 : Rat) = N3.frac (5) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (5 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (5 : Int) = (1 : Int) * 1 * (5 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (5 : Rat)) = N3.frac (1) (5) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P04AtanH3 = N3.frac (8551029377827395911035502043350866253674399) (((693 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_6119f6a0cd304ffa
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((693 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt22 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt23 : (-3245142922049688529 : Int) * (8551029377827395911035502043350866253674399 : Int) * (((693 * 2 ^ 204 : Nat) : Int) : Int) = (-27749312461695525649608629665416569748990731182474699731269071 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((693 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH3) = N3.frac (-27749312461695525649608629665416569748990731182474699731269071) (((693 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (5 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((693 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 693 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 692)
  have hInt27 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((693 * 2 ^ 204 : Nat) : Int) + (-27749312461695525649608629665416569748990731182474699731269071 : Int) * 5) * (((3465 * 2 ^ 204 : Nat) : Int) : Int) = (17678982472435206546961232531551728088021233139151233459165311733 : Int) * 5 * ((693 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH3)) = N3.frac (17678982472435206546961232531551728088021233139151233459165311733) (((3465 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (17678982472435206546961232531551728088021233139151233459165311733 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) = (17678982472435206546961232531551728088021233139151233459165311733 : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (5 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH3)) = q11EdgeS005G011082P04AtanH2 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P04AtanDown ^ 2) 2 3 q11EdgeS005G011082P04AtanH3 q11EdgeS005G011082P04AtanH2 q11EdgeS005G011082P04AtanH3_exact hBridge33
private theorem root158SharedFracBridge_417add075a622eef : q11EdgeS005G011082P04AtanH1 = N3.frac (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123) (((3465 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanH1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanH1_exact : hsum (-q11EdgeS005G011082P04AtanDown ^ 2) 1 5 = q11EdgeS005G011082P04AtanH1 := by
  have hBridge1 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge8 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (-3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P04AtanH1 = N3.frac (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_417add075a622eef
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (3 : Rat) = N3.frac (3) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (3 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (3 : Int) = (1 : Int) * 1 * (3 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (3 : Rat)) = N3.frac (1) (3) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P04AtanH2 = N3.frac (17678982472435206546961232531551728088021233139151233459165311733) (((3465 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_f61e9da3d4ad75a4
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3245142922049688529 : Int) * (17678982472435206546961232531551728088021233139151233459165311733 : Int) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (-57370824839463613262751392819290905146230449163330223943030364497390009733839210757 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH2) = N3.frac (-57370824839463613262751392819290905146230449163330223943030364497390009733839210757) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (3 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) + (-57370824839463613262751392819290905146230449163330223943030364497390009733839210757 : Int) * 3) * (((3465 * 2 ^ 272 : Nat) : Int) : Int) = (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123 : Int) * 3 * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH2)) = N3.frac (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123) (((3465 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) = (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123 : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (3 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH2)) = q11EdgeS005G011082P04AtanH1 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P04AtanDown ^ 2) 1 4 q11EdgeS005G011082P04AtanH2 q11EdgeS005G011082P04AtanH1 q11EdgeS005G011082P04AtanH2_exact hBridge33
private theorem root158SharedFracBridge_e747e9b67aa10877 : q11EdgeS005G011082P04AtanH0 = N3.frac (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773) (((3465 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanH0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanH0_exact : hsum (-q11EdgeS005G011082P04AtanDown ^ 2) 0 6 = q11EdgeS005G011082P04AtanH0 := by
  have hBridge1 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt2 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt3 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt5 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge6 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge1 hBridge1).trans (N3.mul hInt2 hInt3 hInt4 hInt5)
  have hBridge7 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge8 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge7.trans hBridge6
  have hBridge9 : (-(q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (-3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg (fun a : Rat => -a) hBridge8).trans (N3.neg (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)))
  have hBridge10 : q11EdgeS005G011082P04AtanH0 = N3.frac (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_e747e9b67aa10877
  have hBridge11 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge12 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt13 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt14 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt15 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt17 : (1 : Int) * 1 * (1 : Int) = (1 : Int) * 1 * (1 : Int) := by decide +kernel
  have hBridge18 : ((1 : Rat) / (1 : Rat)) = N3.frac (1) (1) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge11 hBridge12).trans (N3.div hInt13 hInt16 hInt14 hInt15 hInt17)
  have hBridge19 : q11EdgeS005G011082P04AtanH1 = N3.frac (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123) (((3465 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_417add075a622eef
  have hInt20 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (((3465 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt22 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt23 : (-3245142922049688529 : Int) * (8707404841257087468424664632107132286931816031716439881704795156004307058281847568123 : Int) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (-28256773190026629118462742108236549819542185465676780255067440536806108135246158652167608548468259161067 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((3465 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge24 : ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH1) = N3.frac (-28256773190026629118462742108236549819542185465676780255067440536806108135246158652167608548468259161067) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge9 hBridge19).trans (N3.mul hInt20 hInt21 hInt22 hInt23)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt27 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt28 : ((1 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) + (-28256773190026629118462742108236549819542185465676780255067440536806108135246158652167608548468259161067 : Int) * 1) * (((3465 * 2 ^ 340 : Nat) : Int) : Int) = (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773 : Int) * 1 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge29 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH1)) = N3.frac (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773) (((3465 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge18 hBridge24).trans (N3.add hInt25 hInt26 hInt27 hInt28)
  have hInt30 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt32 : (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) = (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773 : Int) * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge33 : (((1 : Rat) / (1 : Rat)) + ((-(q11EdgeS005G011082P04AtanDown ^ 2)) * q11EdgeS005G011082P04AtanH1)) = q11EdgeS005G011082P04AtanH0 := by simpa only [hBridge29, hBridge10] using N3.eq hInt30 hInt31 hInt32
  exact q11HornerNext082_exact (-q11EdgeS005G011082P04AtanDown ^ 2) 0 5 q11EdgeS005G011082P04AtanH1 q11EdgeS005G011082P04AtanH0 q11EdgeS005G011082P04AtanH1_exact hBridge33
theorem q11EdgeS005G011082P04AtanP0_exact : (q11EdgeS005G011082P04AtanDown ^ 2) ^ (0 : Nat) = q11EdgeS005G011082P04AtanP0 := by
  have hBridge1 : q11EdgeS005G011082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hInt3 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt4 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (1 : Int) * 1 = (1 : Int) * 1 := by decide +kernel
  have hBridge6 : (1 : Rat) = q11EdgeS005G011082P04AtanP0 := by simpa only [hBridge2, hBridge1] using N3.eq hInt3 hInt4 hInt5
  rw [pow_zero]; exact hBridge6
private theorem root158SharedFracBridge_d573a788a9cf47e6 : q11EdgeS005G011082P04AtanP1 = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanP1, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanP1_exact : (q11EdgeS005G011082P04AtanDown ^ 2) ^ (1 : Nat) = q11EdgeS005G011082P04AtanP1 := by
  have hBridge1 : q11EdgeS005G011082P04AtanP1 = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_d573a788a9cf47e6
  have hBridge2 : q11EdgeS005G011082P04AtanP0 = N3.frac (1) (1) := by simp only [q11EdgeS005G011082P04AtanP0, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge3 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge10 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (1 : Int) * (3245142922049688529 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 1 * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P04AtanP0 * (q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (3245142922049688529 : Int) * ((1 * 2 ^ 68 : Nat) : Int) = (3245142922049688529 : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P04AtanP0 * (q11EdgeS005G011082P04AtanDown ^ 2)) = q11EdgeS005G011082P04AtanP1 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04AtanDown ^ 2) 0 q11EdgeS005G011082P04AtanP0 q11EdgeS005G011082P04AtanP1 q11EdgeS005G011082P04AtanP0_exact hBridge19
private theorem root158SharedFracBridge_08488582c267e88c : q11EdgeS005G011082P04AtanP2 = N3.frac (10530952584529190840380352425914183841) (((1 * 2 ^ 136 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanP2, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanP2_exact : (q11EdgeS005G011082P04AtanDown ^ 2) ^ (2 : Nat) = q11EdgeS005G011082P04AtanP2 := by
  have hBridge1 : q11EdgeS005G011082P04AtanP2 = N3.frac (10530952584529190840380352425914183841) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_08488582c267e88c
  have hBridge2 : q11EdgeS005G011082P04AtanP1 = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := root158SharedFracBridge_d573a788a9cf47e6
  have hBridge3 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge10 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (3245142922049688529 : Int) * (3245142922049688529 : Int) * (((1 * 2 ^ 136 : Nat) : Int) : Int) = (10530952584529190840380352425914183841 : Int) * ((1 * 2 ^ 68 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P04AtanP1 * (q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (10530952584529190840380352425914183841) (((1 * 2 ^ 136 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (10530952584529190840380352425914183841 : Int) * ((1 * 2 ^ 136 : Nat) : Int) = (10530952584529190840380352425914183841 : Int) * ((1 * 2 ^ 136 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P04AtanP1 * (q11EdgeS005G011082P04AtanDown ^ 2)) = q11EdgeS005G011082P04AtanP2 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04AtanDown ^ 2) 1 q11EdgeS005G011082P04AtanP1 q11EdgeS005G011082P04AtanP2 q11EdgeS005G011082P04AtanP1_exact hBridge19
private theorem root158SharedFracBridge_fe22df7e4d71e7f6 : q11EdgeS005G011082P04AtanP3 = N3.frac (34174446242125777900941536113239716583573180677294859889) (((1 * 2 ^ 204 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanP3, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanP3_exact : (q11EdgeS005G011082P04AtanDown ^ 2) ^ (3 : Nat) = q11EdgeS005G011082P04AtanP3 := by
  have hBridge1 : q11EdgeS005G011082P04AtanP3 = N3.frac (34174446242125777900941536113239716583573180677294859889) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_fe22df7e4d71e7f6
  have hBridge2 : q11EdgeS005G011082P04AtanP2 = N3.frac (10530952584529190840380352425914183841) (((1 * 2 ^ 136 : Nat) : Int)) := root158SharedFracBridge_08488582c267e88c
  have hBridge3 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge10 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 136 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 136 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (10530952584529190840380352425914183841 : Int) * (3245142922049688529 : Int) * (((1 * 2 ^ 204 : Nat) : Int) : Int) = (34174446242125777900941536113239716583573180677294859889 : Int) * ((1 * 2 ^ 136 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P04AtanP2 * (q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (34174446242125777900941536113239716583573180677294859889) (((1 * 2 ^ 204 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (34174446242125777900941536113239716583573180677294859889 : Int) * ((1 * 2 ^ 204 : Nat) : Int) = (34174446242125777900941536113239716583573180677294859889 : Int) * ((1 * 2 ^ 204 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P04AtanP2 * (q11EdgeS005G011082P04AtanDown ^ 2)) = q11EdgeS005G011082P04AtanP3 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04AtanDown ^ 2) 2 q11EdgeS005G011082P04AtanP2 q11EdgeS005G011082P04AtanP3 q11EdgeS005G011082P04AtanP2_exact hBridge19
private theorem root158SharedFracBridge_129794c195af3264 : q11EdgeS005G011082P04AtanP4 = N3.frac (110900962337602044352145250790565749404935787685365237587476060945145513281) (((1 * 2 ^ 272 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanP4, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanP4_exact : (q11EdgeS005G011082P04AtanDown ^ 2) ^ (4 : Nat) = q11EdgeS005G011082P04AtanP4 := by
  have hBridge1 : q11EdgeS005G011082P04AtanP4 = N3.frac (110900962337602044352145250790565749404935787685365237587476060945145513281) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_129794c195af3264
  have hBridge2 : q11EdgeS005G011082P04AtanP3 = N3.frac (34174446242125777900941536113239716583573180677294859889) (((1 * 2 ^ 204 : Nat) : Int)) := root158SharedFracBridge_fe22df7e4d71e7f6
  have hBridge3 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge10 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 204 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 204 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (34174446242125777900941536113239716583573180677294859889 : Int) * (3245142922049688529 : Int) * (((1 * 2 ^ 272 : Nat) : Int) : Int) = (110900962337602044352145250790565749404935787685365237587476060945145513281 : Int) * ((1 * 2 ^ 204 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P04AtanP3 * (q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (110900962337602044352145250790565749404935787685365237587476060945145513281) (((1 * 2 ^ 272 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (110900962337602044352145250790565749404935787685365237587476060945145513281 : Int) * ((1 * 2 ^ 272 : Nat) : Int) = (110900962337602044352145250790565749404935787685365237587476060945145513281 : Int) * ((1 * 2 ^ 272 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P04AtanP3 * (q11EdgeS005G011082P04AtanDown ^ 2)) = q11EdgeS005G011082P04AtanP4 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04AtanDown ^ 2) 3 q11EdgeS005G011082P04AtanP3 q11EdgeS005G011082P04AtanP4 q11EdgeS005G011082P04AtanP3_exact hBridge19
private theorem root158SharedFracBridge_cc8ea5671eb68599 : q11EdgeS005G011082P04AtanP5 = N3.frac (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649) (((1 * 2 ^ 340 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanP5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanP5_exact : (q11EdgeS005G011082P04AtanDown ^ 2) ^ (5 : Nat) = q11EdgeS005G011082P04AtanP5 := by
  have hBridge1 : q11EdgeS005G011082P04AtanP5 = N3.frac (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_cc8ea5671eb68599
  have hBridge2 : q11EdgeS005G011082P04AtanP4 = N3.frac (110900962337602044352145250790565749404935787685365237587476060945145513281) (((1 * 2 ^ 272 : Nat) : Int)) := root158SharedFracBridge_129794c195af3264
  have hBridge3 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge10 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 272 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 272 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (110900962337602044352145250790565749404935787685365237587476060945145513281 : Int) * (3245142922049688529 : Int) * (((1 * 2 ^ 340 : Nat) : Int) : Int) = (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649 : Int) * ((1 * 2 ^ 272 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P04AtanP4 * (q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649) (((1 * 2 ^ 340 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) = (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649 : Int) * ((1 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P04AtanP4 * (q11EdgeS005G011082P04AtanDown ^ 2)) = q11EdgeS005G011082P04AtanP5 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04AtanDown ^ 2) 4 q11EdgeS005G011082P04AtanP4 q11EdgeS005G011082P04AtanP5 q11EdgeS005G011082P04AtanP4_exact hBridge19
private theorem root158SharedFracBridge_b9d587b99ee98808 : q11EdgeS005G011082P04AtanP6 = N3.frac (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321) (((1 * 2 ^ 408 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanP6, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanP6_exact : (q11EdgeS005G011082P04AtanDown ^ 2) ^ (6 : Nat) = q11EdgeS005G011082P04AtanP6 := by
  have hBridge1 : q11EdgeS005G011082P04AtanP6 = N3.frac (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_b9d587b99ee98808
  have hBridge2 : q11EdgeS005G011082P04AtanP5 = N3.frac (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649) (((1 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_cc8ea5671eb68599
  have hBridge3 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt4 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt5 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt6 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt7 : (-1801428023 : Int) * (-1801428023 : Int) * (((1 * 2 ^ 68 : Nat) : Int) : Int) = (3245142922049688529 : Int) * 17179869184 * 17179869184 := rfl
  have hBridge8 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge3 hBridge3).trans (N3.mul hInt4 hInt5 hInt6 hInt7)
  have hBridge9 : (q11EdgeS005G011082P04AtanDown ^ 2) = (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanDown) := pow_two q11EdgeS005G011082P04AtanDown
  have hBridge10 : (q11EdgeS005G011082P04AtanDown ^ 2) = N3.frac (3245142922049688529) (((1 * 2 ^ 68 : Nat) : Int)) := hBridge9.trans hBridge8
  have hInt11 : (((1 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt12 : (((1 * 2 ^ 68 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 68 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt13 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt14 : (359889472978368354365334083090170201563172382437371648371388408504036786974972777327882853649 : Int) * (3245142922049688529 : Int) * (((1 * 2 ^ 408 : Nat) : Int) : Int) = (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321 : Int) * ((1 * 2 ^ 340 : Nat) : Int) * ((1 * 2 ^ 68 : Nat) : Int) := rfl
  have hBridge15 : (q11EdgeS005G011082P04AtanP5 * (q11EdgeS005G011082P04AtanDown ^ 2)) = N3.frac (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321) (((1 * 2 ^ 408 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge2 hBridge10).trans (N3.mul hInt11 hInt12 hInt13 hInt14)
  have hInt16 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt17 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt18 : (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321 : Int) * ((1 * 2 ^ 408 : Nat) : Int) = (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321 : Int) * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge19 : (q11EdgeS005G011082P04AtanP5 * (q11EdgeS005G011082P04AtanDown ^ 2)) = q11EdgeS005G011082P04AtanP6 := by simpa only [hBridge15, hBridge1] using N3.eq hInt16 hInt17 hInt18
  exact q11PowerNext082_exact (q11EdgeS005G011082P04AtanDown ^ 2) 5 q11EdgeS005G011082P04AtanP5 q11EdgeS005G011082P04AtanP6 q11EdgeS005G011082P04AtanP5_exact hBridge19
def q11EdgeS005G011082P04AtanSeries : QI := ⟨((-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807 : Rat) / (45045 * 2 ^ 442)), ((-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937 : Rat) / (45045 * 2 ^ 442))⟩
def q11EdgeS005G011082P04AtanShifted : QI := ⟨((6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Rat) / (4295825958251953125 * 2 ^ 442)), ((6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS005G011082P04AtanPositive : QI := ⟨((6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Rat) / (4295825958251953125 * 2 ^ 442)), ((6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Rat) / (4295825958251953125 * 2 ^ 442))⟩
def q11EdgeS005G011082P04AtanValue : QI := ⟨((77242635637 : Rat) / 549755813888), ((38621317819 : Rat) / 274877906944)⟩
private theorem root158SharedFracBridge_b067d05420cc83c7 : q11EdgeS005G011082P04AtanSeries.lo = N3.frac (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_6f20185a32020c8a : q11EdgeS005G011082P04AtanSeries.hi = N3.frac (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937) (((45045 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanSeries, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanSeries_exact : atser q11EdgeS005G011082P04AtanRatio = q11EdgeS005G011082P04AtanSeries := by
  refine q11Atser082_exact q11EdgeS005G011082P04AtanRatio q11EdgeS005G011082P04AtanDown q11EdgeS005G011082P04AtanUp q11EdgeS005G011082P04AtanH0 q11EdgeS005G011082P04AtanP6 q11EdgeS005G011082P04AtanSeries
    q11EdgeS005G011082P04AtanDown_exact q11EdgeS005G011082P04AtanUp_exact q11EdgeS005G011082P04AtanH0_exact q11EdgeS005G011082P04AtanP6_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P04AtanDown = N3.frac (-1801428023) (17179869184) := by simp only [q11EdgeS005G011082P04AtanDown, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082P04AtanUp = N3.frac (-115291393471) (1099511627776) := by simp only [q11EdgeS005G011082P04AtanUp, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge6 : q11EdgeS005G011082P04AtanH0 = N3.frac (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773) (((3465 * 2 ^ 340 : Nat) : Int)) := root158SharedFracBridge_e747e9b67aa10877
  have hBridge7 : q11EdgeS005G011082P04AtanP6 = N3.frac (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321) (((1 * 2 ^ 408 : Nat) : Int)) := root158SharedFracBridge_b9d587b99ee98808
  have hInt8 : 0 < (17179869184 : Int) := by decide +kernel
  have hInt9 : 0 < (1 : Int) := by decide +kernel
  have hInt10 : (-1801428023 : Int) * 1 < (0 : Int) * 17179869184 := by decide +kernel
  have hBridge11 : q11EdgeS005G011082P04AtanDown < (0 : Rat) := by simpa only [hBridge4, hBridge1] using N3.lt hInt8 hInt9 hInt10
  have hInt12 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt13 : (((3465 * 2 ^ 340 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 340 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt14 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt15 : (-1801428023 : Int) * (7732458758456064960463074760061422873871959462452383858173394794302732725504011517092572905637650397002773 : Int) * (((3465 * 2 ^ 374 : Nat) : Int) : Int) = (-13929467894174543634086569929518648366246142289581740585266410975499263477202093145805304317386198109037870490907779 : Int) * 17179869184 * ((3465 * 2 ^ 340 : Nat) : Int) := rfl
  have hBridge16 : (q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanH0) = N3.frac (-13929467894174543634086569929518648366246142289581740585266410975499263477202093145805304317386198109037870490907779) (((3465 * 2 ^ 374 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge6).trans (N3.mul hInt12 hInt13 hInt14 hInt15)
  have hBridge17 : (-q11EdgeS005G011082P04AtanDown) = N3.frac (1801428023) (17179869184) := (congrArg (fun a : Rat => -a) hBridge4).trans (N3.neg (-1801428023) (17179869184))
  have hInt18 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt19 : (((1 * 2 ^ 408 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 408 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt20 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt21 : (1801428023 : Int) * (1167892775955944702792332074253989896560356524407821249252622353003599123385671377994933872884681272060141092321 : Int) * (((1 * 2 ^ 442 : Nat) : Int) : Int) = (2103874774466299401048513348082854219222697553939132678778541712936881680725183056989099430646384690912425105040879511383 : Int) * 17179869184 * ((1 * 2 ^ 408 : Nat) : Int) := rfl
  have hBridge22 : ((-q11EdgeS005G011082P04AtanDown) * q11EdgeS005G011082P04AtanP6) = N3.frac (2103874774466299401048513348082854219222697553939132678778541712936881680725183056989099430646384690912425105040879511383) (((1 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge17 hBridge7).trans (N3.mul hInt18 hInt19 hInt20 hInt21)
  have hBridge23 : (13 : Rat) = N3.frac (13) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (13 : Int)
  have hInt24 : (((1 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 1 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 0)
  have hInt25 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt27 : (13 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (2103874774466299401048513348082854219222697553939132678778541712936881680725183056989099430646384690912425105040879511383 : Int) * 1 * (((13 * 2 ^ 442 : Nat) : Int) : Int) = (2103874774466299401048513348082854219222697553939132678778541712936881680725183056989099430646384690912425105040879511383 : Int) * ((1 * 2 ^ 442 : Nat) : Int) * (13 : Int) := rfl
  have hBridge29 : (((-q11EdgeS005G011082P04AtanDown) * q11EdgeS005G011082P04AtanP6) / (13 : Rat)) = N3.frac (2103874774466299401048513348082854219222697553939132678778541712936881680725183056989099430646384690912425105040879511383) (((13 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a / b) hBridge22 hBridge23).trans (N3.div hInt24 hInt27 hInt25 hInt26 hInt28)
  have hInt30 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt31 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt32 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt33 : ((-13929467894174543634086569929518648366246142289581740585266410975499263477202093145805304317386198109037870490907779 : Int) * ((13 * 2 ^ 442 : Nat) : Int) - (2103874774466299401048513348082854219222697553939132678778541712936881680725183056989099430646384690912425105040879511383 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge34 : ((q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanH0) - (((-q11EdgeS005G011082P04AtanDown) * q11EdgeS005G011082P04AtanP6) / (13 : Rat))) = N3.frac (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge16 hBridge29).trans (N3.sub hInt30 hInt31 hInt32 hInt33)
  have hInt35 : (((3465 * 2 ^ 374 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 3465 374 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 3464)
  have hInt36 : (((13 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 13 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 12)
  have hInt37 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt38 : ((-13929467894174543634086569929518648366246142289581740585266410975499263477202093145805304317386198109037870490907779 : Int) * ((13 * 2 ^ 442 : Nat) : Int) + (2103874774466299401048513348082854219222697553939132678778541712936881680725183056989099430646384690912425105040879511383 : Int) * ((3465 * 2 ^ 374 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-53446292499965390010397253912453739818293990200821758597345680316473517281087447707844668129117451099364440463858185123943201890948597617 : Int) * ((3465 * 2 ^ 374 : Nat) : Int) * ((13 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge39 : ((q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanH0) + (((-q11EdgeS005G011082P04AtanDown) * q11EdgeS005G011082P04AtanP6) / (13 : Rat))) = N3.frac (-53446292499965390010397253912453739818293990200821758597345680316473517281087447707844668129117451099364440463858185123943201890948597617) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge16 hBridge29).trans (N3.add hInt35 hInt36 hInt37 hInt38)
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : (17179869184 : Int) ≠ 0 := by decide +kernel
  have hInt42 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt43 : ((-115291393471 : Int) * 17179869184 - (-1801428023 : Int) * 1099511627776) * (1099511627776 : Int) = (1 : Int) * 1099511627776 * 17179869184 := by decide +kernel
  have hBridge44 : (q11EdgeS005G011082P04AtanUp - q11EdgeS005G011082P04AtanDown) = N3.frac (1) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge5 hBridge4).trans (N3.sub hInt40 hInt41 hInt42 hInt43)
  have hInt45 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt46 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt47 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt48 : ((-53446292499965390010397253912453739818293990200821758597345680316473517281087447707844668129117451099364440463858185123943201890948597617 : Int) * 1099511627776 + (1 : Int) * ((45045 * 2 ^ 442 : Nat) : Int)) * (((45045 * 2 ^ 442 : Nat) : Int) : Int) = (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) * 1099511627776 := rfl
  have hBridge49 : (((q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanH0) + (((-q11EdgeS005G011082P04AtanDown) * q11EdgeS005G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P04AtanUp - q11EdgeS005G011082P04AtanDown)) = N3.frac (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937) (((45045 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge39 hBridge44).trans (N3.add hInt45 hInt46 hInt47 hInt48)
  have hInt50 : (2 : Nat) * 6 + 1 = 13 := by decide +kernel
  have hBridge51 : (2 : Rat) * (6 : Nat) + 1 = 13 := by exact_mod_cast hInt50
  have hBridge52 : q11EdgeS005G011082P04AtanSeries.lo = N3.frac (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b067d05420cc83c7
  have hBridge53 : q11EdgeS005G011082P04AtanSeries.hi = N3.frac (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6f20185a32020c8a
  have hInt54 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt55 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt56 : (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge57 : ((q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanH0) - (((-q11EdgeS005G011082P04AtanDown) * q11EdgeS005G011082P04AtanP6) / (13 : Rat))) = q11EdgeS005G011082P04AtanSeries.lo := by simpa only [hBridge34, hBridge52] using N3.eq hInt54 hInt55 hInt56
  have hInt58 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt59 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt60 : (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) = (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge61 : (((q11EdgeS005G011082P04AtanDown * q11EdgeS005G011082P04AtanH0) + (((-q11EdgeS005G011082P04AtanDown) * q11EdgeS005G011082P04AtanP6) / (13 : Rat))) + (q11EdgeS005G011082P04AtanUp - q11EdgeS005G011082P04AtanDown)) = q11EdgeS005G011082P04AtanSeries.hi := by simpa only [hBridge49, hBridge53] using N3.eq hInt58 hInt59 hInt60
  simp only [q11QIFields082, q11AtserFinish082, abs_of_neg hBridge11, nAtan, hBridge51]
  exact ⟨hBridge57, hBridge61⟩
private theorem root158SharedFracBridge_78a935387127de75 : q11EdgeS005G011082P04AtanShifted.lo = N3.frac (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_4e96b54baed1fd74 : q11EdgeS005G011082P04AtanShifted.hi = N3.frac (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanShifted, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanShifted_exact : atanS q11EdgeS005G011082P04AtanReduced = q11EdgeS005G011082P04AtanShifted := by
  refine q11AtanS082_exact q11EdgeS005G011082P04AtanReduced q11EdgeS005G011082P04AtanRatio q11EdgeS005G011082P04AtanIndex q11EdgeS005G011082P04AtanSeries q11EdgeS005G011082P04AtanShifted
    q11EdgeS005G011082P04AtanIndex_exact q11EdgeS005G011082P04AtanRatio_exact q11EdgeS005G011082P04AtanSeries_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hInt4 : (10 : Nat) ^ 21 = 1000000000000000000000 := by decide +kernel
  have hBridge5 : (10 : Rat) ^ 21 = 1000000000000000000000 := by exact_mod_cast hInt4
  have hBridge6 : (atTab 1).lo = N3.frac (244978663126864154172) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge7 : (atTab 1).hi = N3.frac (244978663126864154174) (1000000000000000000000) := by simp only [atTab, hBridge5, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge8 : q11EdgeS005G011082P04AtanSeries.lo = N3.frac (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_b067d05420cc83c7
  have hBridge9 : q11EdgeS005G011082P04AtanSeries.hi = N3.frac (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937) (((45045 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_6f20185a32020c8a
  have hInt10 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt11 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt12 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt13 : ((244978663126864154172 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-53446292499979969862584305367303006015796204380560971891394478505937452575158100297892093647702385558418819909766208229921135185962481807 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge14 : ((atTab 1).lo + q11EdgeS005G011082P04AtanSeries.lo) = N3.frac (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge6 hBridge8).trans (N3.add hInt10 hInt11 hInt12 hInt13)
  have hInt15 : (1000000000000000000000 : Int) ≠ 0 := by decide +kernel
  have hInt16 : (((45045 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 45045 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 45044)
  have hInt17 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : ((244978663126864154174 : Int) * ((45045 * 2 ^ 442 : Nat) : Int) + (-53446292499500120227363554722769536301882487521305032207593710823931689078225953819309673682669081599610425229390064090417152247592109937 : Int) * 1000000000000000000000) * (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) = (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Int) * 1000000000000000000000 * ((45045 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge19 : ((atTab 1).hi + q11EdgeS005G011082P04AtanSeries.hi) = N3.frac (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge7 hBridge9).trans (N3.add hInt15 hInt16 hInt17 hInt18)
  have hBridge20 : q11EdgeS005G011082P04AtanShifted.lo = N3.frac (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_78a935387127de75
  have hBridge21 : q11EdgeS005G011082P04AtanShifted.hi = N3.frac (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4e96b54baed1fd74
  have hInt22 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt23 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt24 : (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge25 : ((atTab 1).lo + q11EdgeS005G011082P04AtanSeries.lo) = q11EdgeS005G011082P04AtanShifted.lo := by simpa only [hBridge14, hBridge20] using N3.eq hInt22 hInt23 hInt24
  have hInt26 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt27 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt28 : (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge29 : ((atTab 1).hi + q11EdgeS005G011082P04AtanSeries.hi) = q11EdgeS005G011082P04AtanShifted.hi := by simpa only [hBridge19, hBridge21] using N3.eq hInt26 hInt27 hInt28
  simp only [q11QIFields082, q11EdgeS005G011082P04AtanIndex, add]
  exact ⟨hBridge25, hBridge29⟩
private theorem root158SharedFracBridge_c2ba988ce6238133 : q11EdgeS005G011082P04AtanPositive.lo = N3.frac (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
private theorem root158SharedFracBridge_cce4a20ccff4c824 : q11EdgeS005G011082P04AtanPositive.hi = N3.frac (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := by simp only [q11EdgeS005G011082P04AtanPositive, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat, root158_natMulPowRatCast, Nat.cast_one]
theorem q11EdgeS005G011082P04AtanPositive_exact : atanP q11EdgeS005G011082P04AtanMagnitude = q11EdgeS005G011082P04AtanPositive := by
  refine q11AtanP082_exact q11EdgeS005G011082P04AtanMagnitude q11EdgeS005G011082P04AtanReduced q11EdgeS005G011082P04AtanShifted q11EdgeS005G011082P04AtanPositive
    q11EdgeS005G011082P04AtanReduced_exact q11EdgeS005G011082P04AtanShifted_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P04AtanMagnitude = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanMagnitude, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt6 : 0 < (1 : Int) := by decide +kernel
  have hInt7 : (120289567878012376099 : Int) * 1 ≤ (1 : Int) * 850490831612500000000 := by decide +kernel
  have hBridge8 : q11EdgeS005G011082P04AtanMagnitude ≤ (1 : Rat) := by simpa only [hBridge4, hBridge2] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P04AtanShifted.lo = N3.frac (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_78a935387127de75
  have hBridge10 : q11EdgeS005G011082P04AtanShifted.hi = N3.frac (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_4e96b54baed1fd74
  have hBridge11 : q11EdgeS005G011082P04AtanPositive.lo = N3.frac (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c2ba988ce6238133
  have hBridge12 : q11EdgeS005G011082P04AtanPositive.hi = N3.frac (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cce4a20ccff4c824
  have hInt13 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt14 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt15 : (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge16 : q11EdgeS005G011082P04AtanShifted.lo = q11EdgeS005G011082P04AtanPositive.lo := by simpa only [hBridge9, hBridge11] using N3.eq hInt13 hInt14 hInt15
  have hInt17 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt18 : (((4295825958251953125 * 2 ^ 442 : Nat) : Int) : Int) ≠ 0 := Li2Lean.P0.Q11Data.DyadicCertificate.intMulPowNe 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt19 : (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) = (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := rfl
  have hBridge20 : q11EdgeS005G011082P04AtanShifted.hi = q11EdgeS005G011082P04AtanPositive.hi := by simpa only [hBridge10, hBridge12] using N3.eq hInt17 hInt18 hInt19
  simp only [q11QIFields082, q11AtanPFinish082, if_neg (not_lt_of_ge hBridge8)]
  exact ⟨hBridge16, hBridge20⟩
theorem q11EdgeS005G011082P04AtanValue_exact : atanI q11EdgeS005G011082P04AtanArgument = q11EdgeS005G011082P04AtanValue := by
  refine q11AtanI082_exact q11EdgeS005G011082P04AtanArgument q11EdgeS005G011082P04AtanMagnitude q11EdgeS005G011082P04AtanPositive q11EdgeS005G011082P04AtanValue
    q11EdgeS005G011082P04AtanMagnitude_exact q11EdgeS005G011082P04AtanPositive_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P04AtanArgument = N3.frac (120289567878012376099) (850490831612500000000) := by simp only [q11EdgeS005G011082P04AtanArgument, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt5 : 0 < (1 : Int) := by decide +kernel
  have hInt6 : 0 < (850490831612500000000 : Int) := by decide +kernel
  have hInt7 : (0 : Int) * 850490831612500000000 ≤ (120289567878012376099 : Int) * 1 := by decide +kernel
  have hBridge8 : (0 : Rat) ≤ q11EdgeS005G011082P04AtanArgument := by simpa only [hBridge1, hBridge4] using N3.le hInt5 hInt6 hInt7
  have hBridge9 : q11EdgeS005G011082P04AtanPositive.lo = N3.frac (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_c2ba988ce6238133
  have hBridge10 : q11EdgeS005G011082P04AtanPositive.hi = N3.frac (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407) (((4295825958251953125 * 2 ^ 442 : Nat) : Int)) := root158SharedFracBridge_cce4a20ccff4c824
  have hInt11 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt12 : (154485271274 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) ≤ (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 27666693043845734249363250818932906605748295736984199419391390630782596845863148268615926041801885022145394359605745729156642870868762215340181024669696 rfl
  have hInt13 : (6854756226331710066589000125135814520941755346612059062980045641444610743076707557870312238475783117554079548830213508186806628523257874345018319413921 : Int) * 1099511627776 < ((154485271274 : Int)+1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 21120379757588681902867087823537876761944793349071916841762614333586784720583885399288623615604742827619053725455357354060599683499237784659818975330303 rfl
  have hBridge14 : (rdn q11EdgeS005G011082P04AtanPositive.lo) = N3.frac (154485271274) 1099511627776 := root129_rdn_cert (154485271274 : Int) hInt11 hBridge9 hInt12 hInt13
  have hInt15 : 0 < ((4295825958251953125 * 2 ^ 442) : Nat) := Li2Lean.P0.Q11Data.DyadicCertificate.natMulPowPos 4295825958251953125 442 (Li2Lean.P0.Q11Data.DyadicCertificate.natPos 4295825958251953124)
  have hInt16 : ((154485271276 : Int)-1) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) < (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Int) * 1099511627776 := Li2Lean.P0.Q11Data.DyadicCertificate.intLt _ _ 29195501459818608542028408712635012686520357853303651472915613191089744101210801541104802961711197611013287040648610188764064831113407711306932742520831 rfl
  have hInt17 : (6854756226377472093971268050162727935032726191901603031811299709212304363779952998999309253278876002983035418658193586272503331163332842161538253741407 : Int) * 1099511627776 ≤ (154485271276 : Int) * ((4295825958251953125 * 2 ^ 442 : Nat) : Int) := Li2Lean.P0.Q11Data.DyadicCertificate.intLe _ _ 19591571341615807610201929929835770681172731232752464788238391773279637465236232126799746695695430238751161044412492894453177723254592288693067257479168 rfl
  have hBridge18 : (rup q11EdgeS005G011082P04AtanPositive.hi) = N3.frac (154485271276) 1099511627776 := root129_rup_cert (154485271276 : Int) hInt15 hBridge10 hInt16 hInt17
  have hBridge19 : q11EdgeS005G011082P04AtanValue.lo = N3.frac (77242635637) (549755813888) := by simp only [q11EdgeS005G011082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge20 : q11EdgeS005G011082P04AtanValue.hi = N3.frac (38621317819) (274877906944) := by simp only [q11EdgeS005G011082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt21 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt22 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt23 : (154485271274 : Int) * 549755813888 = (77242635637 : Int) * 1099511627776 := by decide +kernel
  have hBridge24 : (rdn q11EdgeS005G011082P04AtanPositive.lo) = q11EdgeS005G011082P04AtanValue.lo := by simpa only [hBridge14, hBridge19] using N3.eq hInt21 hInt22 hInt23
  have hInt25 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt26 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (154485271276 : Int) * 274877906944 = (38621317819 : Int) * 1099511627776 := by decide +kernel
  have hBridge28 : (rup q11EdgeS005G011082P04AtanPositive.hi) = q11EdgeS005G011082P04AtanValue.hi := by simpa only [hBridge18, hBridge20] using N3.eq hInt25 hInt26 hInt27
  simp only [q11QIFields082, if_neg (not_lt_of_ge hBridge8), rnd]
  exact ⟨hBridge24, hBridge28⟩
def q11EdgeS005G011082P04 : EV := ⟨⟨((10867209555 : Rat) / 549755813888), ((21734419115 : Rat) / 1099511627776)⟩, ⟨((143459989235 : Rat) / 1099511627776), ((286919978485 : Rat) / 2199023255552)⟩, ⟨((77242635637 : Rat) / 549755813888), ((38621317819 : Rat) / 274877906944)⟩⟩
theorem q11EdgeS005G011082P04AtU_exact : edge q11EdgeS005G011082P04U q11EdgeS005G011082Y = q11EdgeS005G011082P04 := by
  refine q11Edge082_exact q11EdgeS005G011082P04U q11EdgeS005G011082Y q11EdgeS005G011082P04LogArgument q11EdgeS005G011082P04AtanArgument q11EdgeS005G011082P04LogValue q11EdgeS005G011082P04AtanValue q11EdgeS005G011082P04
    q11EdgeS005G011082P04LogArgument_exact q11EdgeS005G011082P04AtanArgument_exact q11EdgeS005G011082P04LogValue_exact q11EdgeS005G011082P04AtanValue_exact
    ?_
  have hBridge1 : (0 : Rat) = N3.frac (0) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (0 : Int)
  have hBridge2 : (1 : Rat) = N3.frac (1) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (1 : Int)
  have hBridge3 : (2 : Rat) = N3.frac (2) 1 := by simpa only [Int.cast_zero, Int.cast_one, Int.cast_ofNat, Int.cast_neg] using N3.ofInt (2 : Int)
  have hBridge4 : q11EdgeS005G011082P04U = N3.frac (120289567878012376099) (753885727751597005000) := by simp only [q11EdgeS005G011082P04U, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge5 : q11EdgeS005G011082Y = N3.frac (170098166322500000) (150777145550319401) := by simp only [q11EdgeS005G011082Y, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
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
  have hInt17 : 0 < (753885727751597005000 : Int) := by decide +kernel
  have hInt18 : (0 : Int) * 753885727751597005000 ≤ (120289567878012376099 : Int) * 1 := by decide +kernel
  have hBridge19 : (0 : Rat) ≤ q11EdgeS005G011082P04U := by simpa only [hBridge1, hBridge4] using N3.le hInt16 hInt17 hInt18
  have hInt20 : 0 < (1 : Int) := by decide +kernel
  have hInt21 : 0 < (150777145550319401 : Int) := by decide +kernel
  have hInt22 : (0 : Int) * 150777145550319401 ≤ (170098166322500000 : Int) * 1 := by decide +kernel
  have hBridge23 : (0 : Rat) ≤ q11EdgeS005G011082Y := by simpa only [hBridge1, hBridge5] using N3.le hInt20 hInt21 hInt22
  have hBridge24 : q11EdgeS005G011082P04LogValue.lo = N3.frac (143459989235) (549755813888) := by simp only [q11EdgeS005G011082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge25 : q11EdgeS005G011082P04LogValue.hi = N3.frac (286919978485) (1099511627776) := by simp only [q11EdgeS005G011082P04LogValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt26 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt27 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt28 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt29 : (1 : Int) * (143459989235 : Int) * (1099511627776 : Int) = (143459989235 : Int) * 2 * 549755813888 := by decide +kernel
  have hBridge30 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.lo) = N3.frac (143459989235) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge24).trans (N3.mul hInt26 hInt27 hInt28 hInt29)
  have hInt31 : (2 : Int) ≠ 0 := by decide +kernel
  have hInt32 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt33 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt34 : (1 : Int) * (286919978485 : Int) * (2199023255552 : Int) = (286919978485 : Int) * 2 * 1099511627776 := by decide +kernel
  have hBridge35 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.hi) = N3.frac (286919978485) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge11 hBridge25).trans (N3.mul hInt31 hInt32 hInt33 hInt34)
  have hBridge36 : q11EdgeS005G011082P04AtanValue.lo = N3.frac (77242635637) (549755813888) := by simp only [q11EdgeS005G011082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hBridge37 : q11EdgeS005G011082P04AtanValue.hi = N3.frac (38621317819) (274877906944) := by simp only [q11EdgeS005G011082P04AtanValue, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt38 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt39 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt40 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt41 : ((143459989235 : Int) * 1 - (1 : Int) * 1099511627776) * (1099511627776 : Int) = (-956051638541 : Int) * 1099511627776 * 1 := by decide +kernel
  have hBridge42 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.lo) - (1 : Rat)) = N3.frac (-956051638541) (1099511627776) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge30 hBridge2).trans (N3.sub hInt38 hInt39 hInt40 hInt41)
  have hInt43 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt44 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt45 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt46 : (120289567878012376099 : Int) * (-956051638541 : Int) * (828906123677252799551116410880000 : Int) = (-115003038469162572575725695631559 : Int) * 753885727751597005000 * 1099511627776 := by decide +kernel
  have hBridge47 : (q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.lo) - (1 : Rat))) = N3.frac (-115003038469162572575725695631559) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge42).trans (N3.mul hInt43 hInt44 hInt45 hInt46)
  have hInt48 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt49 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt50 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt51 : (170098166322500000 : Int) * (77242635637 : Int) * (2590331636491414998597238784 : Int) = (410588458867834116716640625 : Int) * 150777145550319401 * 549755813888 := by decide +kernel
  have hBridge52 : (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.lo) = N3.frac (410588458867834116716640625) (2590331636491414998597238784) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge36).trans (N3.mul hInt48 hInt49 hInt50 hInt51)
  have hInt53 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt54 : (2590331636491414998597238784 : Int) ≠ 0 := by decide +kernel
  have hInt55 : (828906123677252799551116410880000 : Int) ≠ 0 := by decide +kernel
  have hInt56 : ((-115003038469162572575725695631559 : Int) * 2590331636491414998597238784 + (410588458867834116716640625 : Int) * 828906123677252799551116410880000) * (828906123677252799551116410880000 : Int) = (16385268368544344773599304368441 : Int) * 828906123677252799551116410880000 * 2590331636491414998597238784 := by decide +kernel
  have hBridge57 : ((q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.lo)) = N3.frac (16385268368544344773599304368441) (828906123677252799551116410880000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge47 hBridge52).trans (N3.add hInt53 hInt54 hInt55 hInt56)
  have hInt58 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt59 : (1 : Int) ≠ 0 := by decide +kernel
  have hInt60 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt61 : ((286919978485 : Int) * 1 - (1 : Int) * 2199023255552) * (2199023255552 : Int) = (-1912103277067 : Int) * 2199023255552 * 1 := by decide +kernel
  have hBridge62 : ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.hi) - (1 : Rat)) = N3.frac (-1912103277067) (2199023255552) := (congrArg₂ (fun (a b : Rat) => a - b) hBridge35 hBridge2).trans (N3.sub hInt58 hInt59 hInt60 hInt61)
  have hInt63 : (753885727751597005000 : Int) ≠ 0 := by decide +kernel
  have hInt64 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt65 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt66 : (120289567878012376099 : Int) * (-1912103277067 : Int) * (1657812247354505599102232821760000 : Int) = (-230006076936520801633281205621633 : Int) * 753885727751597005000 * 2199023255552 := by decide +kernel
  have hBridge67 : (q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.hi) - (1 : Rat))) = N3.frac (-230006076936520801633281205621633) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge4 hBridge62).trans (N3.mul hInt63 hInt64 hInt65 hInt66)
  have hInt68 : (150777145550319401 : Int) ≠ 0 := by decide +kernel
  have hInt69 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt70 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt71 : (170098166322500000 : Int) * (38621317819 : Int) * (1295165818245707499298619392 : Int) = (205294229436574842207109375 : Int) * 150777145550319401 * 274877906944 := by decide +kernel
  have hBridge72 : (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.hi) = N3.frac (205294229436574842207109375) (1295165818245707499298619392) := (congrArg₂ (fun (a b : Rat) => a * b) hBridge5 hBridge37).trans (N3.mul hInt68 hInt69 hInt70 hInt71)
  have hInt73 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt74 : (1295165818245707499298619392 : Int) ≠ 0 := by decide +kernel
  have hInt75 : (1657812247354505599102232821760000 : Int) ≠ 0 := by decide +kernel
  have hInt76 : ((-230006076936520801633281205621633 : Int) * 1295165818245707499298619392 + (205294229436574842207109375 : Int) * 1657812247354505599102232821760000) * (1657812247354505599102232821760000 : Int) = (32770536742294996391818794378367 : Int) * 1657812247354505599102232821760000 * 1295165818245707499298619392 := by decide +kernel
  have hBridge77 : ((q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.hi)) = N3.frac (32770536742294996391818794378367) (1657812247354505599102232821760000) := (congrArg₂ (fun (a b : Rat) => a + b) hBridge67 hBridge72).trans (N3.add hInt73 hInt74 hInt75 hInt76)
  have hInt78 : 0 < (828906123677252799551116410880000 : Nat) := by decide +kernel
  have hInt79 : (21734419110 : Int) * 828906123677252799551116410880000 ≤ (16385268368544344773599304368441 : Int) * 1099511627776 := by decide +kernel
  have hInt80 : (16385268368544344773599304368441 : Int) * 1099511627776 < ((21734419110 : Int)+1) * 828906123677252799551116410880000 := by decide +kernel
  have hBridge81 : (rdn ((q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.lo))) = N3.frac (21734419110) 1099511627776 := root129_rdn_cert (21734419110 : Int) hInt78 hBridge57 hInt79 hInt80
  have hInt82 : 0 < (1657812247354505599102232821760000 : Nat) := by decide +kernel
  have hInt83 : ((21734419115 : Int)-1) * 1657812247354505599102232821760000 < (32770536742294996391818794378367 : Int) * 1099511627776 := by decide +kernel
  have hInt84 : (32770536742294996391818794378367 : Int) * 1099511627776 ≤ (21734419115 : Int) * 1657812247354505599102232821760000 := by decide +kernel
  have hBridge85 : (rup ((q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.hi))) = N3.frac (21734419115) 1099511627776 := root129_rup_cert (21734419115 : Int) hInt82 hBridge77 hInt83 hInt84
  have hBridge86 : q11EdgeS005G011082P04.g.lo = N3.frac (10867209555) (549755813888) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt87 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt88 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt89 : (21734419110 : Int) * 549755813888 = (10867209555 : Int) * 1099511627776 := by decide +kernel
  have hBridge90 : (rdn ((q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.lo) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.lo))) = q11EdgeS005G011082P04.g.lo := by simpa only [hBridge81, hBridge86] using N3.eq hInt87 hInt88 hInt89
  have hBridge91 : q11EdgeS005G011082P04.g.hi = N3.frac (21734419115) (1099511627776) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt92 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt93 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt94 : (21734419115 : Int) * 1099511627776 = (21734419115 : Int) * 1099511627776 := by decide +kernel
  have hBridge95 : (rup ((q11EdgeS005G011082P04U * ((((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.hi) - (1 : Rat))) + (q11EdgeS005G011082Y * q11EdgeS005G011082P04AtanValue.hi))) = q11EdgeS005G011082P04.g.hi := by simpa only [hBridge85, hBridge91] using N3.eq hInt92 hInt93 hInt94
  have hBridge96 : q11EdgeS005G011082P04.l.lo = N3.frac (143459989235) (1099511627776) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt97 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt98 : (1099511627776 : Int) ≠ 0 := by decide +kernel
  have hInt99 : (143459989235 : Int) * 1099511627776 = (143459989235 : Int) * 1099511627776 := by decide +kernel
  have hBridge100 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.lo) = q11EdgeS005G011082P04.l.lo := by simpa only [hBridge30, hBridge96] using N3.eq hInt97 hInt98 hInt99
  have hBridge101 : q11EdgeS005G011082P04.l.hi = N3.frac (286919978485) (2199023255552) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt102 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt103 : (2199023255552 : Int) ≠ 0 := by decide +kernel
  have hInt104 : (286919978485 : Int) * 2199023255552 = (286919978485 : Int) * 2199023255552 := by decide +kernel
  have hBridge105 : (((1 : Rat) / (2 : Rat)) * q11EdgeS005G011082P04LogValue.hi) = q11EdgeS005G011082P04.l.hi := by simpa only [hBridge35, hBridge101] using N3.eq hInt102 hInt103 hInt104
  have hBridge106 : q11EdgeS005G011082P04.a.lo = N3.frac (77242635637) (549755813888) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt107 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt108 : (549755813888 : Int) ≠ 0 := by decide +kernel
  have hInt109 : (77242635637 : Int) * 549755813888 = (77242635637 : Int) * 549755813888 := by decide +kernel
  have hBridge110 : q11EdgeS005G011082P04AtanValue.lo = q11EdgeS005G011082P04.a.lo := by simpa only [hBridge36, hBridge106] using N3.eq hInt107 hInt108 hInt109
  have hBridge111 : q11EdgeS005G011082P04.a.hi = N3.frac (38621317819) (274877906944) := by simp only [q11EdgeS005G011082P04, N3.frac, Int.cast_zero, Int.cast_one, Int.cast_neg, Int.cast_ofNat, Nat.cast_ofNat]
  have hInt112 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt113 : (274877906944 : Int) ≠ 0 := by decide +kernel
  have hInt114 : (38621317819 : Int) * 274877906944 = (38621317819 : Int) * 274877906944 := by decide +kernel
  have hBridge115 : q11EdgeS005G011082P04AtanValue.hi = q11EdgeS005G011082P04.a.hi := by simpa only [hBridge37, hBridge111] using N3.eq hInt112 hInt113 hInt114
  simp only [q11EVFields082, q11QIFields082, edgeOf, rnd, add, smul, sub, pt, if_pos hBridge15, if_pos hBridge19, if_pos hBridge23]
  exact ⟨⟨hBridge90, hBridge95⟩, ⟨hBridge100, hBridge105⟩, ⟨hBridge110, hBridge115⟩⟩
theorem q11EdgeS005G011082P04_exact : edge (q11EdgeS005G011082X - pinnedEdge 4) q11EdgeS005G011082Y = q11EdgeS005G011082P04 := by
  rw [q11EdgeS005G011082P04U_exact]
  exact q11EdgeS005G011082P04AtU_exact

end Li2Lean.P0.Q11Data
end
